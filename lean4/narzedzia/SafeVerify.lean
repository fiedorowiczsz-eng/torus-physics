import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
# Standalone Zero-Trust Kernel Replay Verifier (`narzedzia/SafeVerify.lean`)

Single-load, memory-isolated, dynamic-discovery verifier:
1. Loads `TorusPhysics.Main` + `LekcjaModulo` inside an `@[noinline]` scope (`privEnv`), verifies
   `TorusPhysics.Spec` imports only official `Init`/`Std`/`Lean`/`Batteries`/`Aesop`/`Qq`/`Mathlib`
   modules, and rejects any `.axiomInfo`, `.opaqueInfo`, `unsafe`, or non-`._unsafe_rec` `partial`.
2. Dynamically discovers all public calibration tests and `Goal_*` boundaries in `TorusPhysics.Spec`
   together with matching theorems in `TorusPhysics.Main` (requiring floors `≥ 9` calibrations and
   `≥ 26` `Goal_*` anchors).
3. Enforces Safeguard A (`checkNoUnusedHypothesisBinders`): rejects any public theorem in
   `TorusPhysics.Main`, `LekcjaModulo.MilenijneMosty`, or `LekcjaModulo.FizykaStaleZjawiska` that
   drops a non-dependent explicit `Prop` hypothesis binder without using it in the proof body.
4. Audits all discovered calibrations, all discovered `Goal_*` targets, and every `.thmInfo` across
   all project modules in a single shared memoized `Std.HashMap Name UInt8` DFS pass (`0 sorryAx`).
5. Extracts the exact BFS dependency cone (including `_private.*` lemmas mapped via module index)
   and frees `fullEnv` completely BEFORE loading `mathlibBaseEnv` and running
   `Lean.Kernel.Environment.replay` in a separate `@[noinline]` scope (`< 2.5 GB` peak RAM).
-/

open Lean

private abbrev EnvM := ReaderT Environment Id

private instance : MonadEnv EnvM where
  getEnv := read
  modifyEnv _ := pure ()

private def axiomsInEnv (env : Environment) (c : Name) : Array Name :=
  ((Lean.collectAxioms (m := EnvM) c).run env).run

private def printlnFlush (msg : String) : IO Unit := do
  IO.println msg
  (← IO.getStdout).flush

private def isProjectModule (m : Name) : Bool :=
  (`LekcjaModulo).isPrefixOf m || (`LanglandsFirstMainLemma).isPrefixOf m || (`TorusPhysics).isPrefixOf m

private def isTrustedExternalImport (m : Name) : Bool :=
  (`Init).isPrefixOf m || (`Std).isPrefixOf m || (`Lean).isPrefixOf m ||
  (`Batteries).isPrefixOf m || (`Aesop).isPrefixOf m || (`Qq).isPrefixOf m ||
  (`Mathlib).isPrefixOf m || m == `Init || m == `Std || m == `Lean || m == `Mathlib

private def isPublicTopLevelDecl (modName n : Name) : Bool :=
  !Lean.isPrivateName n && !n.isInternalDetail && n.getPrefix == modName

private def isPublicModuleDecl (n : Name) : Bool :=
  !Lean.isPrivateName n && !n.isInternalDetail &&
  (match n with
   | .str _ s => !s.startsWith "_" && !s.startsWith "eq_"
   | _ => true)

private def isSafeguardATargetModule (m : Name) : Bool :=
  m == `TorusPhysics.Main ||
  m == `TorusPhysics.CompactionCore ||
  m == `TorusPhysics.QuantumGravity ||
  (`TorusPhysics.QuantumGravity).isPrefixOf m ||
  m == `TorusPhysics.Branch1_CarryFree.FermatAndBSDRankZero ||
  m == `TorusPhysics.Branch1_CarryFree.LagariasBakerSkolemAndPNT ||
  m == `TorusPhysics.Branch2_CarryCollision.ClayMillenniumCorridors ||
  m == `TorusPhysics.Branch2_CarryCollision.PvsNPWedgeCRTBridge ||
  m == `TorusPhysics.Branch2_CarryCollision.UnaryNoGoAndBezoutWedge ||
  m == `TorusPhysics.Branch2_CarryCollision.PastenLocalGlobalWedge ||
  m == `TorusPhysics.Branch2_CarryCollision.PastenFibre ||
  m == `TorusPhysics.Branch2_CarryCollision.ConditionalComparisons ||
  m == `TorusPhysics.Branch2_CarryCollision.DirichletStripAndWeilLi ||
  m == `TorusPhysics.Branch2_CarryCollision.WronskianAndPrimitiveGRH ||
  m == `TorusPhysics.Branch2_CarryCollision.MumfordNoetherAndSL2CWedge ||
  m == `TorusPhysics.Branch3_EmergentPhysics.WeinbergKoideAndQuantumInfo ||
  m == `TorusPhysics.Branch3_EmergentPhysics.KramersDiracHiggsAndTopology ||
  m == `TorusPhysics.Branch3_EmergentPhysics.HurwitzSU3GWAndDerrickSkyrme ||
  m == `TorusPhysics.Branch3_EmergentPhysics.FourSpaceDiversityAndReferenceClock ||
  m == `TorusPhysics.Branch3_EmergentPhysics.PrimordialOscillatorSelfSimulation ||
  m == `TorusPhysics.Branch3_EmergentPhysics.PrimordialReconstruction ||
  m == `TorusPhysics.Branch3_EmergentPhysics.PrimordialGeneration ||
  m == `TorusPhysics.Branch3_EmergentPhysics.ChemistryMappingsAndFineStructure ||
  m == `TorusPhysics.Branch3_EmergentPhysics.KoideFromGeometryAndBoyleTurokHiggs ||
  m == `TorusPhysics.Branch3_EmergentPhysics.WeakPMNSAndNeutrinos ||
  m == `TorusPhysics.Branch3_EmergentPhysics.NuclearBaryonsDeuteronAndDarkSector ||
  m == `LekcjaModulo.MilenijneMosty ||
  m == `LekcjaModulo.FizykaStaleZjawiska ||
  m == `LekcjaModulo.LabAbcGRH ||
  m == `LekcjaModulo.KorytarzPvsNP

private def allowedAxioms : NameSet :=
  List.foldl (fun s n => s.insert n) {} [``propext, ``Classical.choice, ``Quot.sound]

private structure DiscoveredBoundary where
  calibrations : Array Name := #[]
  specGoals : Array Name := #[]
  mainByGoal : Std.HashMap Name Name := {}

private partial def checkLamForUnusedProp (typeExpr proofExpr : Expr) :
    Meta.MetaM (Option Name) := do
  let ty ← Meta.whnf typeExpr
  match proofExpr with
  | .letE n t v body _ =>
    Meta.withLetDecl n t v fun fvar =>
      checkLamForUnusedProp ty (body.instantiate1 fvar)
  | .lam bName domPr body lbi =>
    match ty with
    | .forallE _ domT retT _ =>
      if lbi == .default && !retT.hasLooseBVar 0 then
        if (← Meta.isProp domT) && !body.hasLooseBVar 0 then
          return some bName
      Meta.withLocalDecl bName lbi domPr fun fvar =>
        checkLamForUnusedProp (retT.instantiate1 fvar) (body.instantiate1 fvar)
    | _ => return none
  | _ =>
    if let some (lhsT, rhsT) := ty.and? then
      if proofExpr.isAppOfArity ``And.intro 4 then
        let args := proofExpr.getAppArgs
        if let some bad ← checkLamForUnusedProp lhsT args[2]! then
          return some bad
        return ← checkLamForUnusedProp rhsT args[3]!
    return none

private def checkSafeguardA (privEnv : Environment) (thms : Array Name) : IO Unit := do
  let action : Meta.MetaM Unit := do
    for thmName in thms do
      let some (.thmInfo val) := privEnv.find? thmName | continue
      if let some bad ← checkLamForUnusedProp val.type val.value then
        throwError "Safeguard A violation in '{thmName}': unused non-dependent Prop hypothesis binder '{bad}'!"
  let _ ← (Meta.MetaM.toIO action
    { fileName := "<safeverify-safeguard-a>", fileMap := FileMap.ofString "" }
    { env := privEnv })

/- Bitmask encoding for single-pass memoized axiom audit across the entire Environment:
   bit 0 (1) = propext, bit 1 (2) = Classical.choice, bit 2 (4) = Quot.sound,
   bit 3 (8) = ANY disallowed axiom, 255 = active DFS ancestor sentinel. -/
private def directDepsOf (ci : ConstantInfo) : Array Name :=
  match ci with
  | .axiomInfo _  => #[]
  | .quotInfo _   => #[]
  | .defnInfo v   => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v    => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .ctorInfo v   => #[v.induct]
  | .recInfo v    =>
    v.all.toArray ++ (v.type.getUsedConstants.filter fun u => !v.all.contains u)
  | .inductInfo v => v.ctors.foldl Array.push v.type.getUsedConstants

private def maskToAxiomStrings (mask : UInt8) : List String :=
  let l1 := if (mask &&& 1) != 0 then [(``propext).toString] else []
  let l2 := if (mask &&& 2) != 0 then l1 ++ [(``Classical.choice).toString] else l1
  if (mask &&& 4) != 0 then l2 ++ [(``Quot.sound).toString] else l2

private def evalAxiomMaskMemo (privEnv : Environment) (root : Name)
    (memo : Std.HashMap Name UInt8) : IO (UInt8 × Std.HashMap Name UInt8) := do
  if let some m := memo[root]? then
    if m != 255 then return (m, memo)
  let mut memo := memo
  let mut stack : Array (Name × Option (Array Name)) := #[(root, none)]
  while !stack.isEmpty do
    let (c, stage) := stack.back!
    stack := stack.pop
    match stage with
    | none =>
      if memo.contains c then
        continue
      match privEnv.find? c with
      | none =>
        throw <| IO.userError s!"Missing constant '{c}' referenced in environment!"
      | some (.axiomInfo _) =>
        let bit : UInt8 :=
          if c == ``propext then 1
          else if c == ``Classical.choice then 2
          else if c == ``Quot.sound then 4
          else 8
        memo := memo.insert c bit
      | some (.quotInfo _) =>
        memo := memo.insert c 0
      | some ci =>
        let deps := directDepsOf ci
        let mut allReady := true
        let mut acc : UInt8 := 0
        for u in deps do
          match memo[u]? with
          | some 255 =>
            acc := acc ||| 0
          | some m =>
            acc := acc ||| m
          | none =>
            if u != c then
              allReady := false
        if allReady then
          memo := memo.insert c acc
        else
          memo := memo.insert c 255
          stack := stack.push (c, some deps)
          for u in deps do
            if u != c && !memo.contains u then
              stack := stack.push (u, none)
    | some deps =>
      let mut acc : UInt8 := 0
      for u in deps do
        match memo[u]? with
        | some 255 => acc := acc ||| 0
        | some m => acc := acc ||| m
        | none => pure ()
      memo := memo.insert c acc
  let finalMask := (memo[root]?).getD 8
  if finalMask == 255 || (finalMask &&& 8) != 0 then
    for ax in axiomsInEnv privEnv root do
      if !allowedAxioms.contains ax then
        throw <| IO.userError s!"Theorem '{root}' depends on disallowed axiom '{ax}'!"
    throw <| IO.userError s!"Theorem '{root}' depends on disallowed axiom!"
  return (finalMask, memo)

private structure ReplayBundle where
  extImports : Array Import
  toReplay : Std.HashMap Name ConstantInfo
  totalProjectConsts : Nat
  projectModuleCount : Nat
  calCount : Nat
  goalCount : Nat
  totalTheorems : Nat

/-- Isolated `@[noinline]` scope: loads `fullEnv` ONCE, audits axioms & Safeguard A, discovers
    dynamic `Spec ↔ Main` boundaries, and returns only the compact `ReplayBundle` so `fullEnv`
    is completely freed before loading `mathlibBaseEnv`. -/
@[noinline]
private def loadAuditAndExtractCone (replayAll : Bool) (tStart : Nat) : IO ReplayBundle := do
  let fullEnv ← importModules #[{ module := `TorusPhysics.Main }, { module := `TorusPhysics.QuantumGravity }, { module := `LekcjaModulo }] {}
  let privEnv := fullEnv.setExporting false
  printlnFlush s!"[SafeVerify] Loaded full environment ({(← IO.monoMsNow) - tStart} ms)."

  let mut specFound := false
  let mut boundary : DiscoveredBoundary := {}
  let mut allProjectConsts : Std.HashMap Name ConstantInfo := {}
  let mut excludedProjectConsts : NameSet := {}
  let mut allTheorems : Array Name := #[]
  let mut safeguardAThms : Array Name := #[]
  let mut seedNames : Array Name := #[]
  let mut extImports : Array Import := #[]
  let mut seenExt : NameSet := {}
  let mut projectModuleCount : Nat := 0

  for idx in [:fullEnv.header.modules.size] do
    let modName := fullEnv.header.modules[idx]!.module
    let md := fullEnv.header.moduleData[idx]!
    if modName == `TorusPhysics.Spec then
      specFound := true
      for imp in md.imports do
        if !isTrustedExternalImport imp.module then
          throw <| IO.userError s!"TorusPhysics.Spec imports non-Mathlib module '{imp.module}'!"

    if isProjectModule modName then
      projectModuleCount := projectModuleCount + 1
      for imp in md.imports do
        if !isProjectModule imp.module && !seenExt.contains imp.module then
          seenExt := seenExt.insert imp.module
          extImports := extImports.push { module := imp.module }
      for ci in md.constants do
        match ci with
        | .axiomInfo _ =>
          throw <| IO.userError s!"Project module '{modName}' defines custom axiom '{ci.name}'!"
        | .opaqueInfo _ =>
          throw <| IO.userError s!"Project module '{modName}' defines opaque constant '{ci.name}'!"
        | _ =>
          if let .inductInfo _ := ci then
            if (`LekcjaModulo).isPrefixOf modName || (`TorusPhysics).isPrefixOf modName then
              throw <| IO.userError s!"Safeguard B failed: authored module '{modName}' defines custom structure/class/inductive '{ci.name}'!"
          let isCompilerRec := ci.name.toString.endsWith "._unsafe_rec"
          if ci.isUnsafe || (ci.isPartial && !isCompilerRec) then
            throw <| IO.userError s!"Project module '{modName}' defines unsafe/partial '{ci.name}'!"
          if ci.isUnsafe || ci.isPartial then
            excludedProjectConsts := excludedProjectConsts.insert ci.name
          else
            allProjectConsts := allProjectConsts.insert ci.name ci
            if ((`TorusPhysics).isPrefixOf modName && modName != `TorusPhysics) ||
               modName == `LekcjaModulo.MilenijneMosty || modName == `LekcjaModulo.FizykaStaleZjawiska ||
               modName == `LekcjaModulo.LabAbcGRH || modName == `LekcjaModulo.KorytarzPvsNP then
              seedNames := seedNames.push ci.name
            if modName == `TorusPhysics.Spec && isPublicTopLevelDecl modName ci.name then
              match ci with
              | .defnInfo v =>
                if v.name.getString!.startsWith "Goal_" then
                  boundary := { boundary with specGoals := boundary.specGoals.push v.name }
              | .thmInfo v =>
                boundary := { boundary with calibrations := boundary.calibrations.push v.name }
              | _ => pure ()
            else if modName == `TorusPhysics.Main && isPublicTopLevelDecl modName ci.name then
              if let .thmInfo v := ci then
                if let .const goalName [] := v.type then
                  if goalName.getPrefix == `TorusPhysics.Spec && goalName.getString!.startsWith "Goal_" then
                    if boundary.mainByGoal.contains goalName then
                      throw <| IO.userError s!"Duplicate Main theorem for Spec goal '{goalName}'!"
                    boundary := { boundary with mainByGoal := boundary.mainByGoal.insert goalName v.name }
            if let .thmInfo _ := ci then
              allTheorems := allTheorems.push ci.name
              if isSafeguardATargetModule modName && isPublicModuleDecl ci.name then
                safeguardAThms := safeguardAThms.push ci.name

  if !specFound then
    throw <| IO.userError "TorusPhysics.Spec not found in module graph!"

  let cals := boundary.calibrations.qsort (·.toString < ·.toString)
  let goals := boundary.specGoals.qsort (·.toString < ·.toString)
  if cals.size < 9 then
    throw <| IO.userError s!"Expected at least 9 Spec calibration theorems, found {cals.size}!"
  if goals.size < 26 then
    throw <| IO.userError s!"Expected at least 26 Spec Goal_* anchors, found {goals.size}!"
  IO.println s!"[SafeVerify] Safeguard B — Verified 0 custom structure/class/inductive declarations in LekcjaModulo.* and TorusPhysics.*."

  let mut targetPairs : Array (Name × Name) := #[]
  for goalName in goals do
    match boundary.mainByGoal[goalName]? with
    | none => throw <| IO.userError s!"Missing theorem in TorusPhysics.Main proving '{goalName}'!"
    | some mainThm => targetPairs := targetPairs.push (mainThm, goalName)

  -- Safeguard A: reject unused non-dependent explicit `Prop` hypothesis binders in core boundary modules
  let tSafeA ← IO.monoMsNow
  checkSafeguardA privEnv safeguardAThms
  printlnFlush s!"[SafeVerify] Safeguard A — Audited {safeguardAThms.size} public boundary/corridor/physics theorems for unused hypotheses ({(← IO.monoMsNow) - tSafeA} ms)."

  -- Phase 2 axiom audit in single shared memo pass while privEnv is in memory
  let tAudit ← IO.monoMsNow
  let mut axiomMemo : Std.HashMap Name UInt8 := {}
  for calName in cals do
    let (mask, memo') ← evalAxiomMaskMemo privEnv calName axiomMemo
    axiomMemo := memo'
    printlnFlush s!"  [CAL] {calName} | axioms={maskToAxiomStrings mask}"

  for (thmName, specName) in targetPairs do
    match privEnv.find? thmName with
    | some (.thmInfo val) =>
      if val.type != mkConst specName then
        throw <| IO.userError s!"Theorem '{thmName}' type mismatches '{specName}' (found: {repr val.type})!"
      let (mask, memo') ← evalAxiomMaskMemo privEnv thmName axiomMemo
      axiomMemo := memo'
      printlnFlush s!"  [OK]  {thmName} : {specName} | axioms={maskToAxiomStrings mask}"
    | _ =>
      throw <| IO.userError s!"Target theorem '{thmName}' missing or not a theorem!"

  for thmName in allTheorems do
    let (_, memo') ← evalAxiomMaskMemo privEnv thmName axiomMemo
    axiomMemo := memo'

  let dtAudit := (← IO.monoMsNow) - tAudit
  printlnFlush s!"[SafeVerify] Phase 2 — Audited {allTheorems.size} theorems across {projectModuleCount} project modules in {dtAudit} ms (0 sorryAx, 0 custom axioms)."

  -- Exact unbounded BFS dependency cone (tracks `_private.*` via `allProjectConsts` + `excludedProjectConsts`)
  let mut toReplay : Std.HashMap Name ConstantInfo := {}
  if replayAll then
    toReplay := allProjectConsts
  else
    let enqueueProject (u : Name) (vis : Std.HashMap Name Unit) (q : Array Name) :
        Std.HashMap Name Unit × Array Name :=
      if (allProjectConsts.contains u || excludedProjectConsts.contains u) && !vis.contains u then
        (vis.insert u (), q.push u)
      else
        (vis, q)
    let mut visitedCone : Std.HashMap Name Unit := {}
    let mut queue : Array Name := #[]
    for s in seedNames do
      if !visitedCone.contains s then
        visitedCone := visitedCone.insert s ()
        queue := queue.push s
    while !queue.isEmpty do
      let c := queue.back!
      queue := queue.pop
      match allProjectConsts[c]? with
      | none =>
        throw <| IO.userError s!"Target dependency cone references excluded/unsafe project symbol '{c}'!"
      | some ci =>
        toReplay := toReplay.insert c ci
        for u in directDepsOf ci do
          let (v', q') := enqueueProject u visitedCone queue
          visitedCone := v'; queue := q'
        match ci with
        | .inductInfo v =>
          for u in v.all do
            let (v', q') := enqueueProject u visitedCone queue
            visitedCone := v'; queue := q'
        | .ctorInfo v =>
          let (v', q') := enqueueProject v.induct visitedCone queue
          visitedCone := v'; queue := q'
        | .recInfo v =>
          for u in v.all do
            let (v', q') := enqueueProject u visitedCone queue
            visitedCone := v'; queue := q'
        | _ => pure ()

  return {
    extImports
    toReplay
    totalProjectConsts := allProjectConsts.size
    projectModuleCount
    calCount := cals.size
    goalCount := targetPairs.size
    totalTheorems := allTheorems.size
  }

/-- Isolated `@[noinline]` scope: loads clean `mathlibBaseEnv` ONLY after `fullEnv` is freed. -/
@[noinline]
private def replayAgainstCleanMathlib (bundle : ReplayBundle) : IO Unit := do
  let t0 ← IO.monoMsNow
  let mathlibBaseEnv ← importModules bundle.extImports {}
  if mathlibBaseEnv.contains `TorusPhysics.Spec.rad ||
     mathlibBaseEnv.contains `TorusPhysics.Main.main_goal_01_skolem_sl2z then
    throw <| IO.userError "Base Mathlib environment is polluted with project definitions!"
  printlnFlush s!"[SafeVerify] Phase 1 — Replaying {bundle.toReplay.size} dependency-cone constants (out of {bundle.totalProjectConsts} across {bundle.projectModuleCount} modules) against clean Mathlib base..."
  let replayedEnv ← Lean.Kernel.Environment.replay bundle.toReplay mathlibBaseEnv.toKernelEnv
  let _ := replayedEnv
  let dt := (← IO.monoMsNow) - t0
  printlnFlush s!"[SafeVerify] Phase 1 — Lean.Kernel.Environment.replay SUCCEEDED from scratch ({dt} ms)."

private def runFullVerification (replayAll : Bool) : IO Unit := do
  let tStart ← IO.monoMsNow
  let bundle ← loadAuditAndExtractCone replayAll tStart
  replayAgainstCleanMathlib bundle
  let dtTotal := (← IO.monoMsNow) - tStart
  printlnFlush s!"[SafeVerify] ALL {bundle.calCount} CALIBRATION TESTS, {bundle.goalCount} ZERO-TRUST TARGETS ({bundle.toReplay.size} replayed constants) & {bundle.totalTheorems} THEOREMS ACROSS {bundle.projectModuleCount} MODULES VERIFIED IN {dtTotal} ms."

def main (args : List String) : IO UInt32 := do
  try
    initSearchPath (← findSysroot)
    runFullVerification (args.contains "--all")
    return 0
  catch err =>
    IO.eprintln s!"FAIL: {err}"
    return 1
