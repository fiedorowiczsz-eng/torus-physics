/-
# Aktualny graf zależności książki — 36 modułów matematycznych

Odtwarzalny zrzut typów, dowodów, definicji oraz domknięć aksjomatów ze wszystkich
36 modułów matematycznych książki, włącznie z pełnym mostem od pierwiastków
do rzeczywistych zliczeń, formalnej dzety i jej analitycznej realizacji. Historyczne eksportery
`GrafPrzejsc.lean` i `GrafWnioski.lean` oraz ich wyniki pozostają bez zmian.

Uruchomienie z katalogu projektu Lean (po standardowym `lake build`):

    lake env lean narzedzia/GrafAktualny.lean

Wynik: `narzedzia/graf-aktualny-lean.json` (ścieżka względem katalogu uruchomienia).
Dla każdej nazwanej stałej książki: rodzaj, moduł, początek zakresu źródłowego,
wypowiedź, docstring, stałe użyte w typie i dowodzie/definicji oraz użyte aksjomaty.
Pole `twierdzenia` obejmuje również definicje i inne rodzaje stałych; filtruj
po `rodzaj`, aby policzyć same twierdzenia. `linia_lean` może wskazywać początek
poprzedzającego docstringu. Pomocnicze stałe książki są rozwijane do nazwanych
zależności; słownik `stale` opisuje wszystkie użyte stałe, również z Mathlib.
Cztery moduły zewnętrznego dowodu Hassego–Davenporta są wydzielone w polach
`moduly_zewnetrzne` i `zewnetrzne_twierdzenia`, z taką samą kontrolą aksjomatów.
Nie są wliczane do autorskich deklaracji książki; ich pochodzenie i licencja
są zapisane w `LanglandsFirstMainLemma/provenance.json`.

Narzędzie tylko czyta środowisko i zapisuje JSON; nie dodaje twierdzeń do książki.
Listę modułów w wyniku odczytuje z jawnych importów poniżej. Ten eksport nie jest
nowym dowodem wszystkich źródeł: korzysta z plików `.olean` po `lake build`.
-/
import LekcjaModulo.Czesc1
import LekcjaModulo.Czesc2
import LekcjaModulo.Czesc3
import LekcjaModulo.Czesc4
import LekcjaModulo.Czesc5
import LekcjaModulo.EpilogDodatki
import LekcjaModulo.Naprawy
import LekcjaModulo.Kandydaci
import LekcjaModulo.Petla.P1
import LekcjaModulo.Petla.P2
import LekcjaModulo.Petla.P3
import LekcjaModulo.Petla.P4
import LekcjaModulo.Petla.P5
import LekcjaModulo.Petla.P6
import LekcjaModulo.Petla.P7
import LekcjaModulo.Wnioski
import LekcjaModulo.Odzysk
import LekcjaModulo.PetlaN
import LekcjaModulo.Stozek
import LekcjaModulo.RHObwarzanek
import LekcjaModulo.JednoLustro
import LekcjaModulo.RzutLustra
import LekcjaModulo.FrobeniusMost
import LekcjaModulo.FrobeniusNormaPierwsza
import LekcjaModulo.FrobeniusKlasyfikacja
import LekcjaModulo.FrobeniusSlad
import LekcjaModulo.FrobeniusRozszerzenia
import LekcjaModulo.FrobeniusDzeta
import LekcjaModulo.FrobeniusPunktyDzeta
import LekcjaModulo.FrobeniusJacobi
import LekcjaModulo.FrobeniusSemiprymitywny
import LekcjaModulo.FrobeniusHasseDavenport
import LekcjaModulo.FrobeniusRozszerzeniaWzor
import LekcjaModulo.FrobeniusDzetaKrzywej
import LekcjaModulo.FrobeniusAnalityka
import LekcjaModulo.FrobeniusSzeregZbiezny
import LekcjaModulo.TorusFraktalHolonomia
import LekcjaModulo.ZanurzenieFraktal3D
import LekcjaModulo.DodatekE_Atlas
import LekcjaModulo.AtomyMendelejew
import LekcjaModulo.SilnikFizyczny
import LekcjaModulo.ArytmetykaObiegow
import LekcjaModulo.GrafPokrycWynikan
import LekcjaModulo.SkolemDomino
import LekcjaModulo.FizykaNoweMosty
import Lean

open Lean Meta

namespace GrafAktualny

/-- Czy stała należy do książki (moduł `LekcjaModulo.*`, poza tym plikiem). -/
def zKsiazki (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    (`LekcjaModulo).isPrefixOf m
  | none => false

/-- Jawnie wydzielone źródła zewnętrznego dowodu Hassego–Davenporta.
Nie są liczone jako autorskie moduły ani twierdzenia książki. -/
def zeWsparcia (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    (`LanglandsFirstMainLemma).isPrefixOf m
  | none => false

def modulStalej (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).toString
  | none => "(bieżący)"

/-- Stała pomocnicza: generowana automatycznie (dowód wyciągnięty, matcher, lemat równań). -/
def pomocnicza (env : Environment) (n : Name) : Bool :=
  n.isInternal || n.isInternalDetail ||
  (Lean.Meta.Match.Extension.getMatcherInfo? env n).isSome ||
  isAuxRecursor env n || isNoConfusion env n ||
  (match n with
   | .str _ s => s.startsWith "eq_" || s == "eq_def" || s == "eq_unfold" || s.startsWith "_" ||
                 s.startsWith "proof_" || s.startsWith "match_"
   | _ => false)

def rodzaj : ConstantInfo → String
  | .thmInfo _ => "twierdzenie"
  | .defnInfo _ => "definicja"
  | .axiomInfo _ => "aksjomat"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "typ"
  | .ctorInfo _ => "konstruktor"
  | .recInfo _ => "rekursor"

def wartosc? : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- Stałe użyte w wyrażeniu, z rozwinięciem pomocniczych stałych książki. -/
partial def uzyte (env : Environment) (e : Expr) : NameSet := Id.run do
  let mut wynik : NameSet := {}
  let mut odwiedzone : NameSet := {}
  let mut kolejka : Array Name := e.getUsedConstants
  while !kolejka.isEmpty do
    let c := kolejka.back!
    kolejka := kolejka.pop
    if odwiedzone.contains c then continue
    odwiedzone := odwiedzone.insert c
    if (zKsiazki env c || zeWsparcia env c) && pomocnicza env c then
      if let some ci := env.find? c then
        kolejka := kolejka ++ ci.type.getUsedConstants
        if let some v := wartosc? ci then
          kolejka := kolejka ++ v.getUsedConstants
    else
      wynik := wynik.insert c
  return wynik

def jsonNazwy (s : NameSet) : Json :=
  Json.arr (s.toArray.qsort (·.toString < ·.toString) |>.map (fun n => Json.str n.toString))

def opisStalej (env : Environment) (c : Name) : MetaM Json := do
  let some ci := env.find? c | return Json.mkObj [("rodzaj", "brak")]
  let inst ← isInstance c
  return Json.mkObj [
    ("rodzaj", Json.str (rodzaj ci)),
    ("modul", Json.str (modulStalej env c)),
    ("instancja", Json.bool inst),
    ("projekcja", Json.bool (env.isProjectionFn c)),
    ("klasa", Json.bool (isClass env c)),
    ("struktura", Json.bool (isStructure env c)),
    ("pomocnicza", Json.bool (pomocnicza env c))]

def zrzut (plik : System.FilePath) : MetaM Unit := do
  let env ← getEnv
  let mut ksiazka : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (zKsiazki env n || zeWsparcia env n) && !pomocnicza env n then
      ksiazka := ksiazka.push n
  ksiazka := ksiazka.qsort (·.toString < ·.toString)
  let mut wpisy : Array Json := #[]
  let mut wpisyZewnetrzne : Array Json := #[]
  let mut wszystkie : NameSet := {}
  for n in ksiazka do
    let some ci := env.find? n | continue
    let typUz := uzyte env ci.type
    let dowUz := match wartosc? ci with
      | some v => uzyte env v
      | none => {}
    for c in typUz.toArray do wszystkie := wszystkie.insert c
    for c in dowUz.toArray do wszystkie := wszystkie.insert c
    let typPP := (← ppExpr ci.type).pretty 160
    let doc ← findDocString? env n
    let linia ← match ← findDeclarationRanges? n with
      | some r => pure (Json.num r.range.pos.line)
      | none => pure Json.null
    let inst ← isInstance n
    let ax ← collectAxioms n
    let wart ← match ci with
      | .defnInfo v => do
        let t := (← ppExpr v.value).pretty 160
        pure (Json.str (if t.length > 400 then (t.take 400).toString ++ " …" else t))
      | _ => pure Json.null
    let wpis := Json.mkObj [
      ("nazwa", Json.str n.toString),
      ("axioms", Json.arr (ax.map (fun a => Json.str a.toString))),
      ("rodzaj", Json.str (rodzaj ci)),
      ("instancja", Json.bool inst),
      ("modul", Json.str (modulStalej env n)),
      ("linia_lean", linia),
      ("wypowiedz", Json.str typPP),
      ("wartosc", wart),
      ("docstring", match doc with | some d => Json.str d | none => Json.null),
      ("stale_wypowiedzi", jsonNazwy typUz),
      ("stale_dowodu", jsonNazwy dowUz)]
    if zKsiazki env n then
      wpisy := wpisy.push wpis
    else
      wpisyZewnetrzne := wpisyZewnetrzne.push wpis
  let mut stale : Array (String × Json) := #[]
  for c in wszystkie.toArray.qsort (·.toString < ·.toString) do
    stale := stale.push (c.toString, ← opisStalej env c)
  let wynik := Json.mkObj [
    ("moduly", Json.arr (env.header.moduleNames.filter (fun m => (`LekcjaModulo).isPrefixOf m)
      |>.map (fun m => Json.str m.toString))),
    ("moduly_zewnetrzne", Json.arr (env.header.moduleNames.filter
      (fun m => (`LanglandsFirstMainLemma).isPrefixOf m)
      |>.map (fun m => Json.str m.toString))),
    ("twierdzenia", Json.arr wpisy),
    ("zewnetrzne_twierdzenia", Json.arr wpisyZewnetrzne),
    ("stale", Json.mkObj stale.toList)]
  IO.FS.writeFile plik (wynik.compress)
  IO.println s!"zapisano {wpisy.size} stałych książki, {wpisyZewnetrzne.size} zewnętrznych, {stale.size} użytych stałych → {plik}"

end GrafAktualny

#eval GrafAktualny.zrzut "narzedzia/graf-aktualny-lean.json"
