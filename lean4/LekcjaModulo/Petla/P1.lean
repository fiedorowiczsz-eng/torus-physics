/-
# Pętla Lean — partia 1, runda 1

Sprawdzacz Lean dla pozycji z `lean-przejscia/petla-pozycje.json` (partia 1).
Nazwy twierdzeń: ID pozycji z podkreślnikami + `_petla`.
Zasada 11: bez `Float`; kąty jako ułamki obrotu, liczby niewymierne tylko jako dokładne
wyrażenia z udowodnionymi widełkami wymiernymi. Bez `sorry`, `axiom`, `native_decide`.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

open Real

namespace LekcjaModulo.Petla.P1

def L : AddSubgroup ℂ := GaussianInt.toComplex.toAddMonoidHom.range

/-- **I-04.24 — pętla.** Mnożenie przez `α` przenosi punkty sklejone obwarzanka `ℂ/ℤ[i]` w
sklejone dokładnie wtedy, gdy `α` jest liczbą całkowitą Gaussa; wtedy schodzi na obwarzanek
jako przekształcenie `ℂ/L → ℂ/L`. -/
theorem I_04_24_petla (α : ℂ) :
    ((∀ z w : ℂ, z - w ∈ L → α * z - α * w ∈ L) ↔ α ∈ L) ∧
    (α ∈ L → ∃ f : ℂ ⧸ L →+ ℂ ⧸ L, ∀ z : ℂ, f (z : ℂ ⧸ L) = ((α * z : ℂ) : ℂ ⧸ L)) := by
  have key : α ∈ L → ∀ u ∈ L, α * u ∈ L := by
    rintro ⟨a, rfl⟩ u ⟨b, rfl⟩
    exact ⟨a * b, by simp⟩
  refine ⟨⟨fun h => ?_, fun h z w hzw => ?_⟩, fun h => ?_⟩
  · have h1 : (1 : ℂ) - 0 ∈ L := ⟨1, by simp⟩
    simpa using h 1 0 h1
  · rw [← mul_sub]; exact key h _ hzw
  · refine ⟨QuotientAddGroup.map L L (AddMonoidHom.mulLeft α) (fun u hu => key h u hu),
      fun z => ?_⟩
    rfl

/-- **I-03.12 — pętla (sedno rachunkowe).** Faza `ω` = 1/N obrotu. (a) Na `N` stanach zegar `U`
i przesunięcie `V` spełniają `UV = ω·VU`, `Uᴺ = Vᴺ = 1`. (b) Każda para odwracalnych macierzy
`d × d` z regułą `UV = ω·VU` wymusza `N ∣ d` (mniej niż N stanów nie wystarcza). -/
theorem I_03_12_petla (N : ℕ) (hN : 0 < N) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    (let U : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j => ω ^ (j : ℕ)
     let V : Matrix (Fin N) (Fin N) ℂ := fun i j => if (i : ℕ) = ((j : ℕ) + 1) % N then 1 else 0
     U * V = ω • (V * U) ∧ U ^ N = 1 ∧ V ^ N = 1) ∧
    (∀ (d : ℕ) (U V : Matrix (Fin d) (Fin d) ℂ), IsUnit U.det → IsUnit V.det →
      U * V = ω • (V * U) → N ∣ d) := by
  intro ω
  have hprim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hωN : ω ^ N = 1 := hprim.pow_eq_one
  have hmod : ∀ m : ℕ, ω ^ (m % N) = ω ^ m := by
    intro m
    conv_rhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hωN, one_pow, one_mul]
  refine ⟨?_, ?_⟩
  · intro U V
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      change (∑ l, U i l * V l j) = ω * ∑ l, V i l * U l j
      simp only [U, V, Matrix.diagonal_apply, ite_mul, mul_ite, zero_mul, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      split_ifs with h
      · rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb])
          (fun hi => absurd (Finset.mem_univ i) hi)]
        simp only [h, hmod, ite_true]
        rw [pow_succ]; ring
      · apply Finset.sum_eq_zero
        intro x _
        split_ifs with h1 h2 <;> first | rfl | (subst h2; exact absurd h1 h)
    · simp only [U, Matrix.diagonal_pow]
      rw [← Matrix.diagonal_one]
      congr 1
      funext j
      simp only [Pi.pow_apply]
      rw [← pow_mul, mul_comm, pow_mul, hωN, one_pow]
    · have hk : ∀ k : ℕ, ∀ i j : Fin N,
          (V ^ k) i j = if (i : ℕ) = ((j : ℕ) + k) % N then 1 else 0 := by
        intro k
        induction k with
        | zero =>
          intro i j
          simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt j.isLt, Fin.ext_iff]
        | succ k ih =>
          intro i j
          rw [pow_succ, Matrix.mul_apply]
          have hj1 : ((j : ℕ) + 1) % N < N := Nat.mod_lt _ hN
          rw [Finset.sum_eq_single (⟨((j : ℕ) + 1) % N, hj1⟩ : Fin N)]
          · simp only [V, ite_true, mul_one, ih]
            congr 1
            apply propext
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]
          · intro l _ hl
            have : ¬ ((l : ℕ) = ((j : ℕ) + 1) % N) := fun h => hl (Fin.ext h)
            simp [V, this]
          · intro h; exact absurd (Finset.mem_univ _) h
      ext i j
      rw [hk, Matrix.one_apply, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      simp only [Fin.ext_iff]
  · intro d U V hU hV h
    have hdet := congrArg Matrix.det h
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Fintype.card_fin] at hdet
    have hne : V.det * U.det ≠ 0 := (hV.mul hU).ne_zero
    have h1 : ω ^ d = 1 := by
      have : (ω ^ d - 1) * (V.det * U.det) = 0 := by rw [sub_mul, ← hdet]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hne
    exact hprim.dvd_of_pow_eq_one d h1


/-- szybkie potęgowanie z paliwem (kopia `EpilogDodatki.powF`). -/
def powF {M : Type*} [Monoid M] (x : M) : ℕ → ℕ → M
  | 0, _ => 1
  | f + 1, n => if n = 0 then 1 else
      if n % 2 = 0 then (fun y => y * y) (powF x f (n / 2))
      else (fun y => y * y * x) (powF x f (n / 2))

theorem powF_eq {M : Type*} [Monoid M] (x : M) : ∀ f n, n < 2 ^ f → powF x f n = x ^ n := by
  intro f
  induction f with
  | zero => intro n hn; simp at hn; subst hn; simp [powF]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [powF]
    have h2 : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
    have hn' : n = n / 2 + n / 2 + n % 2 := by omega
    simp only [powF, h0, ite_false]
    rw [ih _ h2]
    split_ifs with hm
    · conv_rhs => rw [hn', hm, add_zero, pow_add]
    · have h1 : n % 2 = 1 := by omega
      conv_rhs => rw [hn', h1, pow_add, pow_add, pow_one]

/-- macierz kota Arnolda modulo `N` (jak `EpilogDodatki.kot`). -/
def kot (N : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) := !![2, 1; 1, 1]

/-! ### Certyfikat okresów kota dla N = 1 … 2000 -/

def mulT (N : ℕ) (X Y : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((X.1 * Y.1 + X.2.1 * Y.2.2.1) % N, (X.1 * Y.2.1 + X.2.1 * Y.2.2.2) % N,
   (X.2.2.1 * Y.1 + X.2.2.2 * Y.2.2.1) % N, (X.2.2.1 * Y.2.1 + X.2.2.2 * Y.2.2.2) % N)

def powT (N : ℕ) (A : ℕ × ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _ => (1 % N, 0, 0, 1 % N)
  | f + 1, n => if n = 0 then (1 % N, 0, 0, 1 % N) else
      let y := powT N A f (n / 2)
      if n % 2 = 0 then mulT N y y else mulT N (mulT N y y) A

def okresy : List ℕ := [1,3,4,3,10,12,8,6,12,30,5,12,14,24,20,12,18,12,9,30,8,15,24,12,50,42,36,24,7,60,15,24,20,18,40,12,38,9,28,30,20,24,44,15,60,24,16,12,56,150,36,42,54,36,10,24,36,21,29,60,30,15,24,48,70,60,68,18,24,120,35,12,74,114,100,9,40,84,39,60,108,60,84,24,90,132,28,30,22,60,56,24,60,48,90,24,98,168,60,150,25,36,104,42,40,54,36,36,54,30,76,24,38,36,120,21,84,87,72,60,55,30,20,15,250,24,128,96,44,210,65,60,72,204,180,18,138,24,23,120,16,105,70,12,70,222,56,114,74,300,25,18,36,120,30,84,158,39,108,120,24,108,164,60,20,84,168,24,182,90,36,132,174,84,200,60,116,66,89,60,45,168,60,24,190,60,90,48,72,90,95,48,194,294,140,168,198,60,11,150,68,75,56,36,20,312,24,84,45,120,21,54,140,36,220,36,120,54,148,30,126,228,224,24,300,114,228,36,57,120,40,42,26,84,80,87,156,72,119,60,120,165,324,30,280,60,126,30,84,750,125,24,120,384,180,192,258,132,152,210,84,195,88,60,270,72,44,204,134,180,135,36,56,138,50,24,278,69,60,120,28,48,284,105,180,210,40,24,306,210,196,222,294,168,290,114,180,222,168,300,88,75,100,36,30,36,44,120,104,30,155,84,314,474,120,39,318,108,35,240,36,24,18,108,350,492,108,60,16,60,55,84,228,168,340,24,338,546,76,90,15,36,392,132,120,174,116,84,87,600,252,120,118,348,70,66,72,267,179,60,171,45,220,168,370,60,368,24,60,570,216,60,374,90,500,48,14,72,189,90,128,285,384,96,40,582,132,294,194,420,72,168,260,198,390,60,398,33,72,300,100,204,210,75,540,168,190,36,204,60,276,312,232,24,420,168,92,45,209,120,42,21,48,54,450,420,120,36,140,660,215,36,434,120,140,54,72,444,219,30,168,126,444,228,110,672,148,48,224,300,20,114,100,228,280,36,458,57,36,120,23,120,464,84,60,78,468,84,136,240,316,174,220,156,450,72,108,357,239,120,266,120,24,165,490,324,488,30,164,840,245,60,126,126,60,60,280,84,249,750,168,375,504,24,50,120,364,384,127,180,296,384,36,258,520,132,80,456,348,210,13,84,524,195,200,264,90,60,552,270,348,72,140,132,180,204,356,402,280,180,45,135,180,72,270,168,548,138,60,150,63,24,312,834,380,69,62,60,308,120,180,84,188,48,190,852,216,210,284,180,285,210,380,120,600,48,578,306,388,210,168,588,270,222,420,294,588,168,45,870,396,228,594,180,360,222,44,168,299,300,300,264,204,75,110,300,608,72,56,30,112,36,614,132,20,120,618,312,103,30,72,465,88,84,1250,942,180,474,342,120,315,78,84,318,640,108,56,105,420,480,320,36,644,24,220,18,648,108,145,1050,120,492,654,108,130,60,444,48,329,60,110,165,252,84,360,228,168,168,224,1020,30,24,674,1014,900,546,226,228,392,90,228,15,684,36,690,1176,228,132,378,120,69,174,120,348,230,84,180,87,52,600,350,252,342,240,80,354,200,348,59,210,156,66,120,72,70,267,476,537,359,60,104,171,120,45,350,660,728,168,972,1110,396,60,734,1104,280,24,340,60,369,570,252,216,248,60,370,1122,84,90,72,1500,375,48,500,42,50,72,758,189,120,90,190,384,216,285,180,384,406,192,96,120,516,582,774,132,150,294,152,582,180,420,35,72,252,168,790,780,788,198,88,390,152,60,210,1194,540,33,114,72,144,600,132,300,370,204,120,210,268,150,101,540,135,168,540,570,820,36,396,204,168,60,410,276,824,312,100,696,828,24,138,420,556,336,504,276,840,45,180,627,419,120,203,42,28,21,910,48,440,108,284,450,456,420,854,120,180,36,858,420,39,660,40,645,864,72,870,1302,612,120,195,420,476,54,588,72,1000,444,878,219,588,60,88,168,884,126,580,444,888,228,128,330,540,672,144,444,890,96,168,672,105,300,54,60,88,114,90,300,908,228,300,840,35,36,420,1374,60,57,520,36,51,120,44,69,70,120,950,1392,312,168,464,60,504,78,620,468,90,84,938,408,628,240,235,948,120,348,360,660,948,156,518,450,636,72,106,108,190,357,140,717,552,240,465,798,36,120,970,24,88,330,36,1470,485,324,184,1464,700,60,326,492,110,840,108,735,984,60,990,126,16,126,264,60,99,120,220,840,110,84,998,249,684,750,280,168,522,375,340,504,54,24,63,150,676,120,1014,1092,280,384,228,381,509,180,255,888,60,768,100,36,546,258,392,1560,103,132,1034,240,120,456,90,348,519,420,116,39,296,84,90,1572,348,390,131,600,525,264,756,90,210,120,200,552,236,270,265,348,1064,72,140,420,490,132,178,180,72,204,266,1068,1100,402,716,840,84,180,48,45,684,135,120,180,64,144,660,270,545,168,1094,1644,740,138,366,60,632,150,368,63,48,24,630,312,180,834,277,1140,25,138,216,186,1120,60,1118,924,748,120,261,180,1124,84,1500,564,168,48,564,570,28,852,520,216,1140,420,756,852,612,180,328,285,384,210,570,1140,570,120,384,600,115,96,1154,1734,40,306,154,1164,90,210,396,168,1164,588,130,270,388,444,168,420,585,294,72,588,400,168,180,45,780,870,590,396,728,456,780,594,1188,180,140,360,796,222,1194,132,1190,168,72,897,270,300,600,300,100,264,120,204,630,150,420,330,696,300,1214,1824,1620,144,406,168,216,30,380,336,408,36,1400,1842,204,132,307,60,205,120,276,618,630,312,1238,309,232,30,666,72,190,465,420,264,308,168,312,3750,276,942,712,180,250,474,836,342,629,120,98,315,84,156,120,84,360,318,144,1920,60,108,612,168,900,105,426,420,213,960,120,960,1284,36,1290,1932,420,24,161,660,215,18,860,648,760,108,1298,435,868,1050,650,120,1304,492,420,654,436,108,360,390,72,120,350,444,440,48,876,987,659,60,660,330,504,165,1350,252,1328,84,444,360,605,228,660,168,220,168,760,672,728,1020,444,30,234,48,670,2022,224,1014,315,900,776,546,20,678,270,228,696,1176,300,180,340,228,112,15,280,684,1368,36,1406,690,916,1176,1374,228,250,264,108,378,792,120,230,69,92,174,1390,120,666,348,464,690,252,84,88,180,60,87,640,156,699,600,468,1050,120,252,140,342,136,480,352,240,252,354,948,600,1420,348,378,177,220,210,56,156,1424,132,900,120,84,72,714,210,108,534,1434,1428,40,537,956,1077,719,120,65,312,532,171,1530,120,1448,90,24,1050,725,660,1454,2184,980,168,240,972,729,1110,488,396,360,60,1470,2202,492,1104,266,840,245,48,980,1020,1450,60,168,369,252,570,740,252,212,216,180,744,1488,60,744,1110,280,1122,1494,84,840,90,996,72,749,1500,117,375,168,48,440,1500,690,42,504,150,151,72,198,2274,100,189,380,120,840,180,1092,570,508,384,150,216,508,570,115,180,765,384,296,1218,220,384,378,96,108,120,408,516,1544,582,520,774,504,132,387,150,80,588,518,456,310,582,348,180,779,420,224,105,52,72,1570,252,1568,168,524,2370,785,780,770,2364,600,198,252,264,263,390,180,456,1584,60,1590,210,552,1194,456,540,836,66,1044,114,70,72,34,144,140,1200,80,132,456,300,180,1110,1608,204,804,120,1068,210,1614,804,90,300,280,303,809,540,405,135,180,168,1750,540,1628,570,180,2460,104,72,840,396,540,204,1638,168,370,60,548,1230,270,276,80,2472,180,312,882,300,896,696,252,828,110,24,1658,138,312,420,25,1668,1664,672,1140,504,1668,276,417,840,124,90,952,180,1700,627,308,1257,888,120,820,609,180,42,1690,84,120,42,188,2730,198,48,1694,1320,380,216,1698,852,283,450,648,456,910,420,30,2562,284,120,427,180,203,36,1140,858,1960,420,450,39,1140,660,215,120,1724,645,600,864,790,144,504,870,1156,1302,578,612,580,120,1164,195,304,420,435,1428,168,108,870,588,1748,72,540,3000,936,444,1754,2634,1260,219,1000,588,879,120,588,264,220,168,590,2652,180,126,210,1740,120,444,396,888,350,228,1778,384,1188,330,966,540,1784,672,360,144,1788,444,447,2670,132,192,820,168,1790,672,1196,105,1032,300,900,54,300,60,1710,264,322,228,612,90,905,300,1064,2724,220,228,312,300,36,840,608,105,608,72,1850,420,168,1374,435,60,915,114,112,1560,1840,36,840,51,1228,120,88,132,882,69,60,210,1848,120,1892,2850,1236,1392,54,312,1080,336,412,1392,910,60,465,504,216,78,1870,1860,1868,468,88,90,187,84,1874,2814,2500,408,626,1884,939,240,180,705,536,948,70,120,684,696,944,360,30,660,1260,948,1890,156,1080,1554,84,450,950,636,870,72,640,318,1908,108,168,570,56,714,638,420,1920,717,1260,552,225,480,342,465,320,798,200,36,80,120,644,2910,965,24,1934,264,660,660,518,36,1112,1470,648,1455,476,324,970,552,580,1464,974,2100,195,120,120,978,360,492,936,330,1308,840,1026,108,350,735,260,984,56,60,445,990,1332,126,658,48,1950,126,1316,264,989,60,568,99,220,240,1990,660,1988,840,252,330,45,84,1994,2994,360,249,1998,684,333,1500]

def sprawdz : ℕ → List ℕ → Bool
  | _, [] => true
  | N, k :: ks => (0 < k && k ≤ 3 * N &&
      powT N (2 % N, 1 % N, 1 % N, 1 % N) 14 k == (1 % N, 0, 0, 1 % N)) && sprawdz (N + 1) ks

theorem sprawdz_okresy : sprawdz 1 okresy = true ∧ okresy.length = 2000 := by decide +kernel

/-- czwórka liczb jako macierz 2 × 2 nad `ZMod N`. -/
def toMat (N : ℕ) (X : ℕ × ℕ × ℕ × ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  !![(X.1 : ZMod N), (X.2.1 : ZMod N); (X.2.2.1 : ZMod N), (X.2.2.2 : ZMod N)]

theorem toMat_mulT (N : ℕ) (X Y : ℕ × ℕ × ℕ × ℕ) :
    toMat N (mulT N X Y) = toMat N X * toMat N Y := by
  obtain ⟨a, b, c, d⟩ := X
  obtain ⟨e, f, g, h⟩ := Y
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat, mulT, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_mod]

theorem toMat_one (N : ℕ) : toMat N (1 % N, 0, 0, 1 % N) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, ZMod.natCast_mod]

theorem toMat_powT (N : ℕ) (A : ℕ × ℕ × ℕ × ℕ) :
    ∀ f n, n < 2 ^ f → toMat N (powT N A f n) = toMat N A ^ n := by
  intro f
  induction f with
  | zero => intro n hn; simp at hn; subst hn; simp [powT, toMat_one]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [powT, toMat_one]
    have h2 : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
    have hn' : n = n / 2 + n / 2 + n % 2 := by omega
    simp only [powT, h0, ite_false]
    split_ifs with hm
    · rw [toMat_mulT, ih _ h2]
      conv_rhs => rw [hn', hm, add_zero, pow_add]
    · have h1 : n % 2 = 1 := by omega
      rw [toMat_mulT, toMat_mulT, ih _ h2]
      conv_rhs => rw [hn', h1, pow_add, pow_add, pow_one]

theorem sprawdz_spec : ∀ (ks : List ℕ) (M : ℕ), sprawdz M ks = true →
    ∀ i (h : i < ks.length) (N : ℕ), N = M + i →
      0 < ks[i] ∧ ks[i] ≤ 3 * N ∧
      powT N (2 % N, 1 % N, 1 % N, 1 % N) 14 ks[i] = (1 % N, 0, 0, 1 % N) := by
  intro ks
  induction ks with
  | nil => intro M _ i h; simp at h
  | cons k ks ih =>
    intro M hs i h N hN
    simp only [sprawdz, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    obtain ⟨⟨⟨h0, h3⟩, hp⟩, hrest⟩ := hs
    cases i with
    | zero => subst hN; exact ⟨h0, h3, hp⟩
    | succ i =>
      exact ih (M + 1) hrest i (by simpa using h) N (by omega)

theorem kot_toMat (N : ℕ) : kot N = toMat N (2 % N, 1 % N, 1 % N, 1 % N) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kot, toMat, ZMod.natCast_mod]

/-- **II-07.16 — pętla.** Dla każdej kraty N × N, N = 1 … 2000, mapa kota wraca po k ≤ 3N
krokach, więc jej okres (rząd macierzy modulo N) nie przekracza 3N. -/
theorem II_07_16_petla : ∀ N ∈ Finset.Icc 1 2000,
    (∃ k, 0 < k ∧ k ≤ 3 * N ∧ kot N ^ k = 1) ∧ orderOf (kot N) ≤ 3 * N := by
  intro N hN
  rw [Finset.mem_Icc] at hN
  obtain ⟨hs, hlen⟩ := sprawdz_okresy
  obtain ⟨h0, h3, hp⟩ := sprawdz_spec okresy 1 hs (N - 1) (by omega) N (by omega)
  have hk : kot N ^ okresy[N - 1] = 1 := by
    rw [kot_toMat, ← toMat_powT N _ 14 _ (by omega), hp, toMat_one]
  exact ⟨⟨_, h0, h3, hk⟩, (orderOf_le_of_pow_eq_one h0 hk).trans h3⟩

/-- **II-07.12 — pętla (część sprawdzalna).** Granica 3N jest osiągana: na kracie 10 × 10
okres kota wynosi dokładnie 30. -/
theorem II_07_12_petla : orderOf (kot 10) = 30 := by
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · rw [← powF_eq _ 5 30 (by norm_num)]; decide +kernel
  · intro q hq hd
    have h235 : q = 2 ∨ q = 3 ∨ q = 5 := by
      have hq30 : q ≤ 30 := Nat.le_of_dvd (by norm_num) hd
      interval_cases q <;> first | omega | (norm_num at hq)
    rcases h235 with rfl | rfl | rfl <;> (rw [← powF_eq _ 5 _ (by norm_num)]; decide +kernel)


/-- Energia trzech wskazówek na gładkich sprężynkach (kopia `Czesc2.Esp`). -/
noncomputable def Esp (x y z : ℝ) : ℝ :=
  (1 - Real.cos (2 * Real.pi * (x - y))) + (1 - Real.cos (2 * Real.pi * (y - z)))

/-- **II-06.18 — pętla.** Prawo `2 − 2|cos(π·d)|` (d w obrotach) nie ma pochodnej w `d = ½`;
z lewej nachylenie `2π`, z prawej `−2π`; energia sprężynek `Esp` jest gładka. -/
theorem II_06_18_petla :
    ¬ DifferentiableAt ℝ (fun d : ℝ => 2 - 2 * |Real.cos (π * d)|) (1 / 2) ∧
    HasDerivWithinAt (fun d : ℝ => 2 - 2 * |Real.cos (π * d)|) (2 * π) (Set.Iic (1 / 2)) (1 / 2) ∧
    HasDerivWithinAt (fun d : ℝ => 2 - 2 * |Real.cos (π * d)|) (-(2 * π)) (Set.Ici (1 / 2))
      (1 / 2) ∧
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ => Esp p.1 p.2.1 p.2.2) := by
  have hc0 : Real.cos (π * (1 / 2)) = 0 := by
    rw [show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two]
  have hcos : HasDerivAt (fun d : ℝ => Real.cos (π * d)) (-Real.sin (π * (1 / 2)) * (π * 1))
      (1 / 2) := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul π).cos
  rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two] at hcos
  -- lewa strona: |cos| = cos na [0, ½]
  have heqL : ∀ d ∈ Set.Icc (0 : ℝ) (1 / 2), |Real.cos (π * d)| = Real.cos (π * d) := by
    intro d hd
    apply abs_of_nonneg
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [Real.pi_pos, hd.1]
    · nlinarith [Real.pi_pos, hd.2]
  -- prawa strona: |cos| = −cos na [½, 1]
  have heqR : ∀ d ∈ Set.Icc (1 / 2 : ℝ) 1, |Real.cos (π * d)| = -Real.cos (π * d) := by
    intro d hd
    apply abs_of_nonpos
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · nlinarith [Real.pi_pos, hd.1]
    · nlinarith [Real.pi_pos, hd.2]
  have hL : HasDerivWithinAt (fun d : ℝ => 2 - 2 * |Real.cos (π * d)|) (2 * π)
      (Set.Iic (1 / 2)) (1 / 2) := by
    have h1 : HasDerivAt (fun d : ℝ => 2 - 2 * Real.cos (π * d)) (2 * π) (1 / 2) := by
      have := (hcos.const_mul 2).const_sub 2
      convert this using 1; ring
    refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsLE (show (0 : ℝ) < 1 / 2 by norm_num)] with d hd
      rw [heqL d hd]
    · rw [heqL _ ⟨by norm_num, le_refl _⟩]
  have hR : HasDerivWithinAt (fun d : ℝ => 2 - 2 * |Real.cos (π * d)|) (-(2 * π))
      (Set.Ici (1 / 2)) (1 / 2) := by
    have h1 : HasDerivAt (fun d : ℝ => 2 + 2 * Real.cos (π * d)) (-(2 * π)) (1 / 2) := by
      have := (hcos.const_mul 2).const_add 2
      convert this using 1; ring
    refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsGE (show (1 / 2 : ℝ) < 1 by norm_num)] with d hd
      rw [heqR d hd]; ring
    · rw [heqR _ ⟨le_refl _, by norm_num⟩]; ring
  refine ⟨?_, hL, hR, ?_⟩
  · intro hd
    -- pochodna musiałaby być równa obu pochodnym jednostronnym: 2π = −2π
    have h2 : HasDerivWithinAt (fun d : ℝ => 2 - 2 * |Real.cos (π * d)|)
        (deriv (fun d : ℝ => 2 - 2 * |Real.cos (π * d)|) (1 / 2)) (Set.Iic (1 / 2)) (1 / 2) :=
      hd.hasDerivAt.hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun d : ℝ => 2 - 2 * |Real.cos (π * d)|)
        (deriv (fun d : ℝ => 2 - 2 * |Real.cos (π * d)|) (1 / 2)) (Set.Ici (1 / 2)) (1 / 2) :=
      hd.hasDerivAt.hasDerivWithinAt
    have uL : UniqueDiffWithinAt ℝ (Set.Iic (1 / 2 : ℝ)) (1 / 2) :=
      uniqueDiffOn_Iic (1 / 2 : ℝ) (1 / 2) (Set.mem_Iic.mpr (le_refl _))
    have uR : UniqueDiffWithinAt ℝ (Set.Ici (1 / 2 : ℝ)) (1 / 2) :=
      uniqueDiffOn_Ici (1 / 2 : ℝ) (1 / 2) (Set.mem_Ici.mpr (le_refl _))
    have e1 := uL.eq_deriv _ hL h2
    have e2 := uR.eq_deriv _ hR h3
    linarith [Real.pi_pos]
  · unfold Esp
    fun_prop

/-- komputerowe 2π = 7074237752028440 / 2⁵⁰ = M / 2⁴⁷ (licznik po skróceniu). -/
def M2pi : ℤ := 884279719003555

/-- komputerowa długość pełnego obrotu w radianach. -/
noncomputable def P : ℝ := (M2pi : ℝ) / 2 ^ 47

/-- **II-07.5 — pętla.** MODEL ⚙: podwajanie i reszta `fmod` w podwójnej precyzji są dokładne,
więc liczymy na `AddCircle P`, gdzie `P = M/2⁴⁷` to komputerowe 2π. (a) `M/2⁴⁷` jest najbliższą
2π wielokrotnością `2⁻⁵⁰`, `M` nieparzyste; (b) start `n/2^e` kiedykolwiek trafia w zero ⇔ `M ∣ n`;
(c) start 0,1 nie trafia nigdy; (d) niepewność `P/2^(j+1)` po `j` krokach to pół tarczy. -/
theorem II_07_5_petla :
    (∀ m : ℤ, |(7074237752028440 : ℝ) / 2 ^ 50 - 2 * π| ≤ |(m : ℝ) / 2 ^ 50 - 2 * π|) ∧
    (7074237752028440 : ℤ) = 8 * M2pi ∧ Odd M2pi ∧
    (∀ (n : ℤ) (e : ℕ), (∃ k : ℕ, (2 ^ k : ℕ) • (((n : ℝ) / 2 ^ e : ℝ) : AddCircle P) = 0) ↔
      M2pi ∣ n) ∧
    ¬ M2pi ∣ 3602879701896397 ∧
    (∀ (x : ℝ) (j : ℕ), (2 ^ j : ℕ) • ((x + P / 2 ^ (j + 1) : ℝ) : AddCircle P) -
      (2 ^ j : ℕ) • ((x : ℝ) : AddCircle P) = ((P / 2 : ℝ) : AddCircle P)) := by
  have hodd : Odd M2pi := ⟨442139859501777, by norm_num [M2pi]⟩
  refine ⟨fun m => ?_, by norm_num [M2pi], hodd, fun n e => ?_, by decide, fun x j => ?_⟩
  · -- widełki: x < 2π < x + 2⁻⁵¹
    have h1 : (7074237752028440 : ℝ) / 2 ^ 50 < 2 * π := by
      have := Real.pi_gt_d20; norm_num at this ⊢; linarith
    have h2 : 2 * π < (7074237752028440 : ℝ) / 2 ^ 50 + 1 / 2 ^ 51 := by
      have := Real.pi_lt_d20; norm_num at this ⊢; linarith
    rw [abs_of_neg (by linarith)]
    rcases lt_trichotomy m 7074237752028440 with h | h | h
    · have hm : (m : ℝ) ≤ 7074237752028439 := by exact_mod_cast (by omega : m ≤ 7074237752028439)
      have : (m : ℝ) / 2 ^ 50 ≤ 7074237752028439 / 2 ^ 50 := by gcongr
      rw [abs_of_neg (by norm_num at this ⊢; linarith)]
      norm_num at this ⊢; linarith
    · subst h; push_cast; rw [abs_of_neg (by linarith)]
    · have hm : (7074237752028441 : ℝ) ≤ m := by exact_mod_cast (by omega : 7074237752028441 ≤ m)
      have : (7074237752028441 : ℝ) / 2 ^ 50 ≤ (m : ℝ) / 2 ^ 50 := by gcongr
      rw [abs_of_pos (by norm_num at this h2 ⊢; linarith)]
      norm_num at this h1 h2 ⊢; linarith
  · have hcop : IsCoprime M2pi 2 := by
      obtain ⟨r, hr⟩ := hodd
      exact ⟨1, -r, by rw [hr]; ring⟩
    constructor
    · rintro ⟨k, hk⟩
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hk
      obtain ⟨t, ht⟩ := hk
      rw [zsmul_eq_mul, nsmul_eq_mul, P] at ht
      push_cast at ht
      have hR : ((t * M2pi * 2 ^ e : ℤ) : ℝ) = ((2 ^ (k + 47) * n : ℤ) : ℝ) := by
        push_cast
        field_simp at ht
        rw [pow_add]
        linear_combination ht
      have hZ : t * M2pi * 2 ^ e = 2 ^ (k + 47) * n := by exact_mod_cast hR
      have hdvd : M2pi ∣ 2 ^ (k + 47) * n := ⟨t * 2 ^ e, by rw [← hZ]; ring⟩
      exact (hcop.pow_right).dvd_of_dvd_mul_left hdvd
    · rintro ⟨s, rfl⟩
      refine ⟨e, ?_⟩
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨2 ^ 47 * s, ?_⟩
      rw [zsmul_eq_mul, nsmul_eq_mul, P]
      push_cast
      field_simp
      ring
  · rw [← nsmul_sub, ← AddCircle.coe_sub, ← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul]; push_cast
    field_simp
    ring


theorem rzad65539 : orderOf (65539 : ZMod (2 ^ 31)) = 2 ^ 29 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime_pow ?_ ?_
  · rw [← powF_eq (65539 : ZMod (2 ^ 31)) 30 (2 ^ 28) (by norm_num)]; decide +kernel
  · rw [← powF_eq (65539 : ZMod (2 ^ 31)) 30 (2 ^ (28 + 1)) (by norm_num)]; decide +kernel

/-- **II-06.10 — pętla (RANDU).** Rząd 65539 modulo 2³¹ to 2²⁹ (pełny okres przy nieparzystym
starcie); orbita to dokładnie liczby o trzech najmłodszych cyfrach równych `x0` albo `3·x0`
(mod 8); każda ósemka kresek `[8t, 8t + 8)`, a także każde okno ośmiu kolejnych kresek
`[u, u + 8)`, dostaje w okresie dokładnie dwie liczby. -/
theorem II_06_10_petla (x0 : ZMod (2 ^ 31)) (hx0 : Odd x0.val) :
    orderOf (65539 : ZMod (2 ^ 31)) = 2 ^ 29 ∧
    Set.range (fun k : ℕ => (65539 : ZMod (2 ^ 31)) ^ k * x0) =
      {r | r.val % 8 = x0.val % 8 ∨ r.val % 8 = (3 * x0.val) % 8} ∧
    (∀ t < 2 ^ 28, ((Finset.range (2 ^ 29)).filter fun k =>
      ((65539 : ZMod (2 ^ 31)) ^ k * x0).val / 8 = t).card = 2) ∧
    ∀ u, u + 8 ≤ 2 ^ 31 → ((Finset.range (2 ^ 29)).filter fun k =>
      u ≤ ((65539 : ZMod (2 ^ 31)) ^ k * x0).val ∧
        ((65539 : ZMod (2 ^ 31)) ^ k * x0).val < u + 8).card = 2 := by
  set g : ZMod (2 ^ 31) := 65539 with hg
  set a := x0.val % 8 with ha
  set b := (3 * x0.val) % 8 with hb
  have hab : a ≠ b := by
    obtain ⟨c, hc⟩ := hx0
    simp only [ha, hb, hc]; omega
  -- rząd
  have hord : orderOf g = 2 ^ 29 := rzad65539
  -- rzut na ZMod 8
  have h8 : (8 : ℕ) ∣ 2 ^ 31 := ⟨2 ^ 28, by norm_num⟩
  set q := ZMod.castHom h8 (ZMod 8) with hq
  have hqval : ∀ r : ZMod (2 ^ 31), (q r).val = r.val % 8 := by
    intro r
    rw [hq, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hqg : q g = 3 := by rw [hg, map_ofNat]; decide
  have h3 : ∀ k : ℕ, (3 : ZMod 8) ^ k = 1 ∨ (3 : ZMod 8) ^ k = 3 := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h <;> rw [h]
      · right; rfl
      · left; rfl
  have hqx0 : q x0 = ((x0.val : ℕ) : ZMod 8) := by
    rw [hq, ZMod.castHom_apply, ZMod.cast_eq_val]
  -- zbiór S i jego ósemki
  let inS : ZMod (2 ^ 31) → Prop := fun r => r.val % 8 = a ∨ r.val % 8 = b
  have hsub : ∀ k : ℕ, inS (g ^ k * x0) := by
    intro k
    show (g ^ k * x0).val % 8 = a ∨ (g ^ k * x0).val % 8 = b
    rw [← hqval, map_mul, map_pow, hqg, hqx0]
    rcases h3 k with h | h <;> rw [h]
    · left; rw [one_mul, ZMod.val_natCast]
    · right
      rw [show (3 : ZMod 8) * ((x0.val : ℕ) : ZMod 8) = ((3 * x0.val : ℕ) : ZMod 8) by push_cast; ring,
        ZMod.val_natCast]
  have hfib : ∀ t < 2 ^ 28, (Finset.univ.filter fun r : ZMod (2 ^ 31) => inS r ∧ r.val / 8 = t) =
      {((8 * t + a : ℕ) : ZMod (2 ^ 31)), ((8 * t + b : ℕ) : ZMod (2 ^ 31))} := by
    intro t ht
    have ha8 : a < 8 := Nat.mod_lt _ (by norm_num)
    have hb8 : b < 8 := Nat.mod_lt _ (by norm_num)
    have hva : ((8 * t + a : ℕ) : ZMod (2 ^ 31)).val = 8 * t + a :=
      ZMod.val_natCast_of_lt (by omega)
    have hvb : ((8 * t + b : ℕ) : ZMod (2 ^ 31)).val = 8 * t + b :=
      ZMod.val_natCast_of_lt (by omega)
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, inS]
    constructor
    · rintro ⟨h | h, ht'⟩
      · left
        rw [← ZMod.natCast_zmod_val r]; congr 1; omega
      · right
        rw [← ZMod.natCast_zmod_val r]; congr 1; omega
    · rintro (rfl | rfl)
      · rw [hva]; omega
      · rw [hvb]; omega
  have hfibcard : ∀ t < 2 ^ 28,
      (Finset.univ.filter fun r : ZMod (2 ^ 31) => inS r ∧ r.val / 8 = t).card = 2 := by
    intro t ht
    rw [hfib t ht]
    apply Finset.card_pair
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt] at this
    · omega
    · have : b < 8 := Nat.mod_lt _ (by norm_num); omega
  -- dowolne okno ośmiu kolejnych kresek [u, u + 8)
  have hwin : ∀ u, u + 8 ≤ 2 ^ 31 → (Finset.univ.filter fun r : ZMod (2 ^ 31) =>
      inS r ∧ (u ≤ r.val ∧ r.val < u + 8)).card = 2 := by
    intro u hu
    have ha8 : a < 8 := Nat.mod_lt _ (by norm_num)
    have hb8 : b < 8 := Nat.mod_lt _ (by norm_num)
    have hva : ((u + (a + 8 - u % 8) % 8 : ℕ) : ZMod (2 ^ 31)).val = u + (a + 8 - u % 8) % 8 :=
      ZMod.val_natCast_of_lt (by omega)
    have hvb : ((u + (b + 8 - u % 8) % 8 : ℕ) : ZMod (2 ^ 31)).val = u + (b + 8 - u % 8) % 8 :=
      ZMod.val_natCast_of_lt (by omega)
    have hset : (Finset.univ.filter fun r : ZMod (2 ^ 31) =>
        inS r ∧ (u ≤ r.val ∧ r.val < u + 8)) =
        {((u + (a + 8 - u % 8) % 8 : ℕ) : ZMod (2 ^ 31)),
          ((u + (b + 8 - u % 8) % 8 : ℕ) : ZMod (2 ^ 31))} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, inS]
      constructor
      · rintro ⟨h | h, h1, h2⟩
        · left
          rw [← ZMod.natCast_zmod_val r]; congr 1; omega
        · right
          rw [← ZMod.natCast_zmod_val r]; congr 1; omega
      · rintro (rfl | rfl)
        · rw [hva]; omega
        · rw [hvb]; omega
    rw [hset]
    apply Finset.card_pair
    intro h
    have := congrArg ZMod.val h
    rw [hva, hvb] at this
    omega
  let Sf : Finset (ZMod (2 ^ 31)) := Finset.univ.filter inS
  have hSf : Sf.card = 2 ^ 29 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun r : ZMod (2 ^ 31) => r.val / 8)
      (t := Finset.range (2 ^ 28))]
    · rw [Finset.sum_congr rfl (g := fun _ => 2)]
      · simp
      · intro t ht
        rw [Finset.mem_range] at ht
        show (Finset.filter (fun r : ZMod (2 ^ 31) => r.val / 8 = t)
          (Finset.univ.filter inS)).card = 2
        rw [Finset.filter_filter]
        exact hfibcard t ht
    · intro r _
      simp only [Finset.mem_coe, Finset.mem_range]
      have := ZMod.val_lt r
      omega
  -- obraz okresu
  have hunit : IsUnit x0 := by
    rw [← ZMod.natCast_zmod_val x0, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right 31 (Nat.coprime_two_right.mpr hx0)
  have hinj : Set.InjOn (fun k : ℕ => g ^ k * x0) (Finset.range (2 ^ 29) : Set ℕ) := by
    intro i hi j hj hij
    have h' : g ^ i = g ^ j := hunit.mul_left_injective hij
    refine pow_injOn_Iio_orderOf ?_ ?_ h'
    · rw [hord]; simpa using hi
    · rw [hord]; simpa using hj
  let T : Finset (ZMod (2 ^ 31)) := (Finset.range (2 ^ 29)).image (fun k : ℕ => g ^ k * x0)
  have hTcard : T.card = 2 ^ 29 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hTS : T = Sf := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub k⟩
    · rw [hSf, hTcard]
  refine ⟨hord, ?_, ?_, ?_⟩
  · ext r
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩; exact hsub k
    · intro hr
      have : r ∈ T := by rw [hTS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp this
      exact ⟨k, rfl⟩
  · intro t ht
    rw [← Finset.card_image_of_injOn (hinj.mono (by intro k hk; exact (Finset.mem_filter.mp hk).1)),
      show (Finset.image (fun k => g ^ k * x0) ((Finset.range (2 ^ 29)).filter
        fun k => (g ^ k * x0).val / 8 = t)) = T.filter (fun r => r.val / 8 = t)
        from by
          ext r
          simp only [T, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨k, ⟨hk, hP⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hP⟩
          · rintro ⟨⟨k, hk, rfl⟩, hP⟩; exact ⟨k, ⟨hk, hP⟩, rfl⟩]
    rw [hTS]
    show (Finset.filter (fun r : ZMod (2 ^ 31) => r.val / 8 = t)
      (Finset.univ.filter inS)).card = 2
    rw [Finset.filter_filter]
    exact hfibcard t ht
  · intro u hu
    rw [← Finset.card_image_of_injOn (hinj.mono (by intro k hk; exact (Finset.mem_filter.mp hk).1)),
      show (Finset.image (fun k => g ^ k * x0) ((Finset.range (2 ^ 29)).filter
        fun k => u ≤ (g ^ k * x0).val ∧ (g ^ k * x0).val < u + 8)) =
          T.filter (fun r => u ≤ r.val ∧ r.val < u + 8)
        from by
          ext r
          simp only [T, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨k, ⟨hk, hP⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hP⟩
          · rintro ⟨⟨k, hk, rfl⟩, hP⟩; exact ⟨k, ⟨hk, hP⟩, rfl⟩]
    rw [hTS]
    show (Finset.filter (fun r : ZMod (2 ^ 31) => u ≤ r.val ∧ r.val < u + 8)
      (Finset.univ.filter inS)).card = 2
    rw [Finset.filter_filter]
    exact hwin u hu


theorem min_mul_le (cc X M : ℤ) (h0 : 0 ≤ X) (h1 : X ≤ M) : min cc 0 * M ≤ cc * X := by
  rcases le_total cc 0 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

theorem le_max_mul (cc X M : ℤ) (h0 : 0 ≤ X) (h1 : X ≤ M) : cc * X ≤ max cc 0 * M := by
  rcases le_total cc 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem max_sub_min (cc : ℤ) : max cc 0 - min cc 0 = |cc| := by
  rcases le_total cc 0 with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h]; ring

/-- wartości `K = (S − d)/m` mieszczą się w `W + 1` kolejnych liczbach całkowitych. -/
theorem kbound (m : ℤ) (hm : 0 < m) (S d Nn Pz W K : ℤ) (Slo : Nn * (m - 1) ≤ S)
    (Shi : S ≤ Pz * (m - 1)) (hw : Pz - Nn ≤ W) (hW : 0 ≤ W) (hK : S = d + K * m) :
    (Nn * (m - 1) - d) / m ≤ K ∧ K < (Nn * (m - 1) - d) / m + W + 1 := by
  have f1 := Int.ediv_mul_le (Nn * (m - 1) - d) hm.ne'
  have f2 := Int.lt_ediv_add_one_mul_self (Nn * (m - 1) - d) hm
  set K₀ := (Nn * (m - 1) - d) / m
  constructor
  · have : K₀ * m ≤ K * m := by linarith
    exact le_of_mul_le_mul_right this hm
  · have p1 : (Pz - Nn) * (m - 1) ≤ W * (m - 1) := mul_le_mul_of_nonneg_right hw (by linarith)
    have p2 : W * (m - 1) ≤ W * m := mul_le_mul_of_nonneg_left (by linarith) hW
    have : (K - K₀ - 1) * m < W * m := by nlinarith
    have := lt_of_mul_lt_mul_right this hm.le
    linarith

theorem II_06_8_petla (m a c B : ℕ) (hm : 0 < m) (hB : m < (B + 1) ^ 3) :
    ∃ c₁ c₂ c₃ : ℤ, (c₁, c₂, c₃) ≠ 0 ∧ |c₁| ≤ B ∧ |c₂| ≤ B ∧ |c₃| ≤ B ∧ ∃ d K₀ : ℤ,
      ∀ x : ℕ → ℕ, (∀ k, x (k + 1) = (a * x k + c) % m) → x 0 < m →
        ∀ k, ∃ K : ℤ, K₀ ≤ K ∧ K < K₀ + 3 * B + 1 ∧
          c₁ * x k + c₂ * x (k + 1) + c₃ * x (k + 2) = d + K * m := by
  -- szufladki: (B+1)³ trójek (i, j, l), tylko m reszt i + j·a + l·a² mod m
  let f : Fin (B + 1) × Fin (B + 1) × Fin (B + 1) → Fin m :=
    fun p => ⟨((p.1 : ℕ) + (p.2.1 : ℕ) * a + (p.2.2 : ℕ) * a ^ 2) % m, Nat.mod_lt _ hm⟩
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin (B + 1) × Fin (B + 1) × Fin (B + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc m < (B + 1) ^ 3 := hB
      _ = (B + 1) * ((B + 1) * (B + 1)) := by ring
  obtain ⟨⟨i, j, l⟩, ⟨i', j', l'⟩, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmod : ((i : ℕ) + (j : ℕ) * a + (l : ℕ) * a ^ 2) % m =
      ((i' : ℕ) + (j' : ℕ) * a + (l' : ℕ) * a ^ 2) % m := congrArg Fin.val hfeq
  have hdvd := (Nat.modEq_iff_dvd.mp hmod)
  push_cast at hdvd
  set c₁ : ℤ := (i : ℤ) - (i' : ℤ) with hc₁
  set c₂ : ℤ := (j : ℤ) - (j' : ℤ) with hc₂
  set c₃ : ℤ := (l : ℤ) - (l' : ℤ) with hc₃
  obtain ⟨t, ht⟩ : (m : ℤ) ∣ c₁ + c₂ * a + c₃ * a ^ 2 := by
    obtain ⟨s, hs⟩ := hdvd
    exact ⟨-s, by rw [hc₁, hc₂, hc₃]; linear_combination -hs⟩
  have hi := i.isLt; have hi' := i'.isLt; have hj := j.isLt; have hj' := j'.isLt
  have hl := l.isLt; have hl' := l'.isLt
  have b1 : |c₁| ≤ B := by rw [abs_le]; constructor <;> omega
  have b2 : |c₂| ≤ B := by rw [abs_le]; constructor <;> omega
  have b3 : |c₃| ≤ B := by rw [abs_le]; constructor <;> omega
  have hne0 : (c₁, c₂, c₃) ≠ 0 := by
    intro h
    simp only [Prod.mk_eq_zero] at h
    obtain ⟨h1, h2, h3⟩ := h
    apply hne
    have e1 : i = i' := Fin.ext (by omega)
    have e2 : j = j' := Fin.ext (by omega)
    have e3 : l = l' := Fin.ext (by omega)
    rw [e1, e2, e3]
  refine ⟨c₁, c₂, c₃, hne0, b1, b2, b3, ?_⟩
  -- płaszczyzny: c₁X₁ + c₂X₂ + c₃X₃ = d + K·m
  set Nn : ℤ := min c₁ 0 + min c₂ 0 + min c₃ 0
  set Pz : ℤ := max c₁ 0 + max c₂ 0 + max c₃ 0
  set d : ℤ := c₂ * c + c₃ * (a + 1) * c
  refine ⟨d, (Nn * ((m : ℤ) - 1) - d) / m, ?_⟩
  intro x hx hx0 k
  have hlt : ∀ n, x n < m := by
    intro n
    cases n with
    | zero => exact hx0
    | succ n => rw [hx n]; exact Nat.mod_lt _ hm
  -- reszty jako równości w ℤ
  have e1 : (x (k + 1) : ℤ) + m * (((a * x k + c) / m : ℕ) : ℤ) = a * x k + c := by
    have := Nat.mod_add_div (a * x k + c) m
    rw [← hx k] at this
    exact_mod_cast this
  have e2 : (x (k + 2) : ℤ) + m * (((a * x (k + 1) + c) / m : ℕ) : ℤ) = a * x (k + 1) + c := by
    have := Nat.mod_add_div (a * x (k + 1) + c) m
    rw [← hx (k + 1)] at this
    exact_mod_cast this
  set q1 : ℤ := (((a * x k + c) / m : ℕ) : ℤ)
  set q2 : ℤ := (((a * x (k + 1) + c) / m : ℕ) : ℤ)
  set X₁ : ℤ := (x k : ℤ)
  set X₂ : ℤ := (x (k + 1) : ℤ)
  set X₃ : ℤ := (x (k + 2) : ℤ)
  set S : ℤ := c₁ * X₁ + c₂ * X₂ + c₃ * X₃
  have hK : S = d + (t * X₁ - c₂ * q1 - c₃ * a * q1 - c₃ * q2) * m := by
    simp only [S, d]
    linear_combination X₁ * ht + (c₂ + c₃ * a) * e1 + c₃ * e2
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have x1lo : 0 ≤ X₁ := by positivity
  have x2lo : 0 ≤ X₂ := by positivity
  have x3lo : 0 ≤ X₃ := by positivity
  have x1hi : X₁ ≤ m - 1 := by have := hlt k; simp only [X₁]; omega
  have x2hi : X₂ ≤ m - 1 := by have := hlt (k + 1); simp only [X₂]; omega
  have x3hi : X₃ ≤ m - 1 := by have := hlt (k + 2); simp only [X₃]; omega
  have Slo : Nn * (m - 1) ≤ S := by
    have := min_mul_le c₁ X₁ _ x1lo x1hi; have := min_mul_le c₂ X₂ _ x2lo x2hi
    have := min_mul_le c₃ X₃ _ x3lo x3hi
    simp only [Nn, S]; linarith
  have Shi : S ≤ Pz * (m - 1) := by
    have := le_max_mul c₁ X₁ _ x1lo x1hi; have := le_max_mul c₂ X₂ _ x2lo x2hi
    have := le_max_mul c₃ X₃ _ x3lo x3hi
    simp only [Pz, S]; linarith
  have width : Pz - Nn ≤ 3 * B := by
    have := max_sub_min c₁; have := max_sub_min c₂; have := max_sub_min c₃
    simp only [Pz, Nn]; linarith
  obtain ⟨hA, hB'⟩ := kbound (m : ℤ) hmZ S d Nn Pz (3 * B) _ Slo Shi width (by positivity) hK
  exact ⟨_, hA, by linarith, by simpa [S] using hK⟩

/-- **II-06.8 — pętla, tarcza 2³¹.** Dla każdego generatora `x ↦ (a·x + c) mod 2³¹` trójki kolejnych
liczb leżą na najwyżej 3871 równoległych płaszczyznach (współczynniki ≤ 1290). Obok: odczyt
granicy Marsaglii, `6·2³¹ < 2400³`, czyli `(6·2³¹)^(1/3) < 2400`. -/
theorem II_06_8_petla_2_31 (a c : ℕ) :
    (∃ c₁ c₂ c₃ : ℤ, (c₁, c₂, c₃) ≠ 0 ∧ |c₁| ≤ 1290 ∧ |c₂| ≤ 1290 ∧ |c₃| ≤ 1290 ∧ ∃ d K₀ : ℤ,
      ∀ x : ℕ → ℕ, (∀ k, x (k + 1) = (a * x k + c) % 2 ^ 31) → x 0 < 2 ^ 31 →
        ∀ k, ∃ K : ℤ, K₀ ≤ K ∧ K < K₀ + 3871 ∧
          c₁ * x k + c₂ * x (k + 1) + c₃ * x (k + 2) = d + K * 2 ^ 31) ∧
    6 * 2 ^ 31 < 2400 ^ 3 := by
  refine ⟨?_, by norm_num⟩
  obtain ⟨c₁, c₂, c₃, h0, h1, h2, h3, d, K₀, h⟩ :=
    II_06_8_petla (2 ^ 31) a c 1290 (by norm_num) (by norm_num)
  refine ⟨c₁, c₂, c₃, h0, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
    d, K₀, fun x hx hx0 k => ?_⟩
  obtain ⟨K, hK1, hK2, hK3⟩ := h x hx hx0 k
  refine ⟨K, hK1, by push_cast at hK2; linarith, by push_cast at hK3; exact hK3⟩


/-- krok rekurencji MT19937 (Matsumoto–Nishimura 1998): górny bit `u`, dolne 31 bitów `v`,
przesunięcie o jeden i macierz `A` (stała 0x9908B0DF). -/
def skret (u v : BitVec 32) : BitVec 32 :=
  let y := (u &&& 0x80000000#32) ||| (v &&& 0x7FFFFFFF#32)
  (y >>> 1) ^^^ (if y.getLsbD 0 then 0x9908B0DF#32 else 0#32)

/-- ciąg słów spełnia rekurencję MT19937 (n = 624, m = 397). -/
def jestMT (x : ℕ → BitVec 32) : Prop := ∀ k, x (k + 624) = x (k + 397) ^^^ skret (x k) (x (k + 1))

/-- mieszanie bitów przed wydaniem liczby (tempering MT19937). -/
def temper (y : BitVec 32) : BitVec 32 :=
  let y := y ^^^ (y >>> 11)
  let y := y ^^^ ((y <<< 7) &&& 0x9D2C5680#32)
  let y := y ^^^ ((y <<< 15) &&& 0xEFC60000#32)
  y ^^^ (y >>> 18)

theorem inj_xor_shr (s : ℕ) (hs : 0 < s) (m : BitVec 32) :
    Function.Injective (fun y : BitVec 32 => y ^^^ ((y >>> s) &&& m)) := by
  intro y y' h
  simp only at h
  set D := y ^^^ y' with hDdef
  have hD : D = (D >>> s) &&& m := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hi := congrArg (fun z : BitVec 32 => z.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at hi ⊢
    simp only [hDdef, BitVec.getLsbD_xor]
    revert hi
    cases y.getLsbD i <;> cases y'.getLsbD i <;> cases y.getLsbD (s + i) <;>
      cases y'.getLsbD (s + i) <;> cases m.getLsbD i <;> decide
  have hn : D.toNat ≤ D.toNat / 2 ^ s := by
    have h1 : D.toNat = ((D >>> s) &&& m).toNat := congrArg BitVec.toNat hD
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
    calc D.toNat = D.toNat / 2 ^ s &&& m.toNat := h1
      _ ≤ D.toNat / 2 ^ s := Nat.and_le_left
  have h0 : D.toNat = 0 := by
    by_contra hne
    have hpos : 0 < D.toNat := Nat.pos_of_ne_zero hne
    have : D.toNat / 2 ^ s < D.toNat :=
      Nat.div_lt_self hpos (Nat.one_lt_two_pow (by omega))
    omega
  have hD0 : D = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0)
  exact BitVec.xor_eq_zero_iff.mp hD0

theorem inj_xor_shl (s : ℕ) (hs : 0 < s) (m : BitVec 32) :
    Function.Injective (fun y : BitVec 32 => y ^^^ ((y <<< s) &&& m)) := by
  intro y y' h
  simp only at h
  set D := y ^^^ y' with hDdef
  have hD : ∀ i, D.getLsbD i = ((D <<< s) &&& m).getLsbD i := by
    intro i
    have hi := congrArg (fun z : BitVec 32 => z.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft] at hi ⊢
    simp only [hDdef, BitVec.getLsbD_xor]
    revert hi
    cases y.getLsbD i <;> cases y'.getLsbD i <;> cases y.getLsbD (i - s) <;>
      cases y'.getLsbD (i - s) <;> cases m.getLsbD i <;> cases decide (i < 32) <;>
      cases decide (i < s) <;> decide
  have hz : ∀ i, D.getLsbD i = false := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rw [hD i, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
      by_cases his : i < s
      · simp [his]
      · rw [ih (i - s) (by omega)]; simp
  have hD0 : D = 0#32 := BitVec.eq_of_getLsbD_eq (fun i _ => by rw [hz i]; simp)
  exact BitVec.xor_eq_zero_iff.mp hD0

theorem temper_injective : Function.Injective temper := by
  have e : temper = (fun y : BitVec 32 => y ^^^ ((y >>> 18) &&& BitVec.allOnes 32)) ∘
      (fun y : BitVec 32 => y ^^^ ((y <<< 15) &&& 0xEFC60000#32)) ∘
      (fun y : BitVec 32 => y ^^^ ((y <<< 7) &&& 0x9D2C5680#32)) ∘
      (fun y : BitVec 32 => y ^^^ ((y >>> 11) &&& BitVec.allOnes 32)) := by
    funext y
    have ha : ∀ z : BitVec 32, z &&& BitVec.allOnes 32 = z := fun z => BitVec.and_allOnes
    simp only [Function.comp_apply, ha]
    rfl
  rw [e]
  exact (inj_xor_shr 18 (by norm_num) _).comp ((inj_xor_shl 15 (by norm_num) _).comp
    ((inj_xor_shl 7 (by norm_num) _).comp (inj_xor_shr 11 (by norm_num) _)))

theorem II_06_14_petla :
    Function.Injective temper ∧
    ∀ x x' : ℕ → BitVec 32, jestMT x → jestMT x' → ∀ j,
      (∀ i < 624, temper (x (j + i)) = temper (x' (j + i))) →
      ∀ k ≥ j, temper (x k) = temper (x' k) := by
  refine ⟨temper_injective, ?_⟩
  intro x x' hx hx' j hobs
  have hw : ∀ k ≥ j, x k = x' k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hlt : k < j + 624
      · have := hobs (k - j) (by omega)
        rw [show j + (k - j) = k by omega] at this
        exact temper_injective this
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 624 := ⟨k - 624, by omega⟩
        rw [hx k', hx' k', ih k' (by omega) (by omega), ih (k' + 1) (by omega) (by omega),
          ih (k' + 397) (by omega) (by omega)]
  intro k hk
  rw [hw k hk]


/-- pasjans „zegar”: `gra f st c` = liczba odkrytych kart, gdy zaczynamy od stosu `c`
(stosy `st`, karta na wierzchu = głowa listy; paliwo `f`). Odkryta karta `k` wędruje pod
stos `k` (już się jej nie odkrywa), a gra toczy się dalej od stosu `k`. -/
def gra : ℕ → List (List ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, st, c => match st.getD c [] with
    | [] => 0
    | k :: r => 1 + gra f (st.set c r) k

/-- stosy z talii: stos `i` to karty `i·s … i·s + s − 1`. -/
def stosy (n s : ℕ) (t : List ℕ) : List (List ℕ) :=
  (List.range n).map fun i => (t.drop (i * s)).take s

/-- wygrana: odkryte wszystkie `n·s` kart, start ze stosu `n − 1` (środek, króle). -/
def wygrana (n s : ℕ) (t : List ℕ) : Bool := gra (n * s) (stosy n s t) (n - 1) == n * s

/-- wszystkie ułożenia talii o licznościach `c` (ranga `r` ma `c[r]` kart), leksykograficznie. -/
def ul : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | f + 1, c => if c.all (· == 0) then [[]] else
      (List.range c.length).flatMap fun r =>
        if 0 < c.getD r 0 then (ul f (c.set r (c.getD r 0 - 1))).map (r :: ·) else []

/-- talie: `n` rang po `s` kart. -/
def talie (n s : ℕ) : List (List ℕ) := ul (n * s) (List.replicate n s)

/-- sprawdzenie jednej talii `n × s`: każde ułożenie ma `s` kart każdej rangi, ułożenia są
ściśle rosnące leksykograficznie (więc różne), jest ich `(ns)!/(s!)ⁿ`, a wygrywa dokładnie
co `n`-te. -/
def sprawdzTalie (n s : ℕ) : Bool :=
  let D := talie n s
  D.all (fun t => t.length == n * s && (List.range n).all fun i => t.count i == s) &&
  decide (List.IsChain (· < ·) D) &&
  D.length == (n * s).factorial / s.factorial ^ n &&
  n * (D.filter (wygrana n s)).length == D.length

theorem sprawdzTalie_spec (n s : ℕ) (h : sprawdzTalie n s = true) :
    (∀ t ∈ talie n s, t.length = n * s ∧ ∀ i < n, t.count i = s) ∧ (talie n s).Nodup ∧
    (talie n s).length = (n * s).factorial / s.factorial ^ n ∧
    n * ((talie n s).filter (wygrana n s)).length = (talie n s).length := by
  simp only [sprawdzTalie, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨fun t ht => ⟨(h1 t ht).1, fun i hi => (h1 t ht).2 i hi⟩,
    (List.isChain_iff_pairwise.mp h2).imp ne_of_lt, h3, h4⟩

/-- przeliczenie w jądrze dziewięciu małych talii. -/
theorem male_talie : ∀ p ∈ [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1)],
    sprawdzTalie p.1 p.2 = true := by decide +kernel

/-- **II-05.5 — pętla (część sprawdzalna).** W pasjansie „zegar” z `n` stosami po `s` kart
szansa wygranej wynosi dokładnie `1/n` dla każdej z dziewięciu talii
(n, s) ∈ {(2,1), (2,2), (2,3), (3,1), (3,2), (3,3), (4,1), (4,2), (5,1)}: lista `talie n s`
to różne ułożenia z `s` kartami każdej rangi, jest ich `(ns)!/(s!)ⁿ` (czyli wszystkie), a
wygranych jest dokładnie `1/n` z nich. -/
theorem II_05_5_petla : ∀ p ∈ [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1)],
    (∀ t ∈ talie p.1 p.2, t.length = p.1 * p.2 ∧ ∀ i < p.1, t.count i = p.2) ∧
    (talie p.1 p.2).Nodup ∧
    (talie p.1 p.2).length = (p.1 * p.2).factorial / p.2.factorial ^ p.1 ∧
    p.1 * ((talie p.1 p.2).filter (wygrana p.1 p.2)).length = (talie p.1 p.2).length :=
  fun p hp => sprawdzTalie_spec p.1 p.2 (male_talie p hp)

/-! ### II-05.5, runda 2: lista `talie n s` jest pełna (każde ułożenie na niej jest). -/

theorem getD_set_eq (c : List ℕ) (r v i : ℕ) (hr : r < c.length) :
    (c.set r v).getD i 0 = if i = r then v else c.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem ul_pelne : ∀ (t : List ℕ) (f : ℕ) (c : List ℕ), t.length ≤ f →
    (∀ i, t.count i = c.getD i 0) → t ∈ ul f c := by
  intro t
  induction t with
  | nil =>
    intro f c _ hc
    cases f with
    | zero => simp [ul]
    | succ f =>
      have hall : c.all (· == 0) = true := by
        rw [List.all_eq_true]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have := hc i
        simp only [List.count_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some] at this
        simp [← this]
      simp [ul, hall]
  | cons r t ih =>
    intro f c hf hc
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hcr : 0 < c.getD r 0 := by
      rw [← hc r]; simp
    have hrl : r < c.length := by
      by_contra h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hcr
      exact absurd hcr (lt_irrefl 0)
    have hnall : c.all (· == 0) = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [List.all_eq_true] at h
      have := h (c[r]) (List.getElem_mem hrl)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl,
        Option.getD_some] at hcr
      simp at this; omega
    simp only [ul, hnall, Bool.false_eq_true, ite_false, List.mem_flatMap, List.mem_range]
    refine ⟨r, hrl, ?_⟩
    simp only [hcr, ite_true]
    refine List.mem_map.mpr ⟨t, ih f _ (by simp at hf; omega) ?_, rfl⟩
    intro i
    rw [getD_set_eq c r _ i hrl]
    have := hc i
    rw [List.count_cons] at this
    split_ifs with h
    · subst h; simp only [List.getD_eq_getElem?_getD] at *; simp at this; omega
    · have h' : ¬ (r = i) := fun e => h e.symm
      simpa [h'] using this

/-- każde ułożenie talii (n rang po s kart) jest na liście `talie n s`. -/
theorem talie_pelne (n s : ℕ) (t : List ℕ) (hl : t.length = n * s)
    (hc : ∀ i < n, t.count i = s) (hz : ∀ x ∈ t, x < n) : t ∈ talie n s := by
  refine ul_pelne t _ _ hl.le fun i => ?_
  by_cases hi : i < n
  · simp [hc i hi, List.getD_eq_getElem?_getD, hi]
  · rw [List.count_eq_zero_of_not_mem (fun h => hi (hz i h))]
    simp [List.getD_eq_getElem?_getD, hi]

theorem ul_lt : ∀ (f : ℕ) (c t : List ℕ), t ∈ ul f c → ∀ x ∈ t, x < c.length := by
  intro f
  induction f with
  | zero => intro c t ht; simp [ul] at ht; simp [ht]
  | succ f ih =>
    intro c t ht
    simp only [ul] at ht
    split_ifs at ht with h
    · simp at ht; simp [ht]
    · simp only [List.mem_flatMap, List.mem_range] at ht
      obtain ⟨r, hr, ht⟩ := ht
      split_ifs at ht with hc
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hr
        · simpa using ih _ t' ht' x hx
      · simp at ht

/-- **II-05.5 — pętla, wersja „wszystkie ułożenia”.** Dla każdej z dziewięciu małych talii
lista `talie n s` to dokładnie wszystkie ułożenia (`n·s` kart, po `s` każdej z rang `0 … n − 1`),
bez powtórzeń, a wygrywa dokładnie `1/n` z nich (bez odwołania do wzoru na liczbę ułożeń). -/
theorem II_05_5_petla_wszystkie :
    ∀ p ∈ [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1)],
    (∀ t : List ℕ, t ∈ talie p.1 p.2 ↔
      t.length = p.1 * p.2 ∧ (∀ i < p.1, t.count i = p.2) ∧ ∀ x ∈ t, x < p.1) ∧
    (talie p.1 p.2).Nodup ∧
    p.1 * ((talie p.1 p.2).filter (wygrana p.1 p.2)).length = (talie p.1 p.2).length := by
  intro p hp
  obtain ⟨h1, h2, -, h4⟩ := II_05_5_petla p hp
  refine ⟨fun t => ⟨fun ht => ⟨(h1 t ht).1, (h1 t ht).2, ?_⟩,
    fun ⟨hl, hc, hz⟩ => talie_pelne _ _ t hl hc hz⟩, h2, h4⟩
  simpa [talie] using ul_lt _ _ t ht


section KoloWzor
open Finset


/-- liczba odstępów długości `g` w pełnym (cyklicznym) obiegu koła `W`. -/
def Mbezp (W g : ℕ) : ℕ := ((Finset.range W).filter fun n => Nat.Coprime n W ∧
  Nat.Coprime (n + g) W ∧ ∀ j ∈ Finset.Ioo 0 g, ¬ Nat.Coprime (n + j) W).card

/-- liczba różnych reszt modulo `p` w zbiorze `H`. -/
def nu (p : ℕ) (H : Finset ℕ) : ℕ := (H.image (· % p)).card

/-- wzór włączeń i wyłączeń (dodatek B). -/
def Mwzor (ps : Finset ℕ) (g : ℕ) : ℤ := ∑ J ∈ (Finset.Ioo 0 g).powerset,
  (-1 : ℤ) ^ J.card * ∏ p ∈ ps, ((p : ℤ) - nu p (insert 0 (insert g J)))

theorem coprime_mod (a p : ℕ) : Nat.Coprime a p ↔ Nat.Coprime (a % p) p := by
  simp only [Nat.Coprime]; rw [Nat.gcd_comm a p, Nat.gcd_rec p a]

theorem coprime_add_mod (n h p : ℕ) : Nat.Coprime (n + h) p ↔ Nat.Coprime (n % p + h) p := by
  rw [coprime_mod (n + h), coprime_mod (n % p + h), Nat.mod_add_mod]

/-- chińskie twierdzenie o resztach w wersji „liczenia”: warunki na resztę mod `m` i mod `k`
(względnie pierwsze) liczą się niezależnie. -/
theorem crt_count (m k : ℕ) (hmk : Nat.Coprime m k) (P Q : ℕ → Prop) [DecidablePred P]
    [DecidablePred Q] :
    ((range (m * k)).filter fun n => P (n % m) ∧ Q (n % k)).card =
      ((range m).filter P).card * ((range k).filter Q).card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [← card_product]
  refine card_bij (fun n _ => (n % m, n % k)) ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_range, mem_product] at hn ⊢
    exact ⟨⟨Nat.mod_lt _ hm, hn.2.1⟩, ⟨Nat.mod_lt _ hk, hn.2.2⟩⟩
  · intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    simp only [mem_filter, mem_range] at ha hb
    have := (Nat.modEq_and_modEq_iff_modEq_mul hmk).mp ⟨hab.1, hab.2⟩
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
  · rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_filter, mem_range] at hab
    obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hmk a b
    have hlt := Nat.chineseRemainder_lt_mul hmk a b hm.ne' hk.ne'
    have h1 : (Nat.chineseRemainder hmk a b).1 % m = a := by
      have := (Nat.chineseRemainder hmk a b).2.1
      unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hab.1.1]
    have h2 : (Nat.chineseRemainder hmk a b).1 % k = b := by
      have := (Nat.chineseRemainder hmk a b).2.2
      unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hab.2.1]
    refine ⟨(Nat.chineseRemainder hmk a b).1, ?_, ?_⟩
    · simp only [mem_filter, mem_range]; rw [h1, h2]; exact ⟨hlt, hab.1.2, hab.2.2⟩
    · rw [h1, h2]

theorem aux_mod (p r u : ℕ) (hr : r < p) (hu : u < p) : (r + u) % p = 0 ↔ (p - u) % p = r := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · rw [add_zero, Nat.mod_eq_of_lt hr, Nat.sub_zero, Nat.mod_self]; omega
  rw [Nat.mod_eq_of_lt (show p - u < p by omega)]
  by_cases hs : r + u < p
  · rw [Nat.mod_eq_of_lt hs]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem aux_inj (p u v : ℕ) (hu : u < p) (hv : v < p) (h : (p - u) % p = (p - v) % p) : u = v := by
  have e : ∀ w, w < p → (p - w) % p = if w = 0 then 0 else p - w := by
    intro w hw
    split_ifs with h0
    · subst h0; simp
    · exact Nat.mod_eq_of_lt (by omega)
  rw [e u hu, e v hv] at h
  split_ifs at h <;> omega

theorem nu_le (p : ℕ) (hp : 0 < p) (H : Finset ℕ) : nu p H ≤ p := by
  unfold nu
  calc (H.image (· % p)).card ≤ (range p).card :=
        card_le_card (fun x hx => by
          obtain ⟨h, _, rfl⟩ := mem_image.mp hx
          exact mem_range.mpr (Nat.mod_lt _ hp))
    _ = p := card_range p

/-- jedna liczba pierwsza: reszt `r` mod `p`, dla których żadne `r + h` (h ∈ H) nie dzieli się
przez `p`, jest `p − ν_p(H)`. -/
theorem prime_count (p : ℕ) (hp : p.Prime) (H : Finset ℕ) :
    ((range p).filter fun r => ∀ h ∈ H, Nat.Coprime (r + h) p).card = p - nu p H := by
  set bad := (H.image (· % p)).image (fun u => (p - u) % p)
  have hp0 := hp.pos
  have key : ∀ r < p, (∀ h ∈ H, Nat.Coprime (r + h) p) ↔ r ∉ bad := by
    intro r hr
    simp only [bad, mem_image, not_exists, not_and]
    constructor
    · rintro hall u ⟨h, hh, rfl⟩ heq
      have hc := hall h hh
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod_mod,
        aux_mod p r (h % p) hr (Nat.mod_lt _ hp0)] at hc
      exact hc heq
    · intro hn h hh
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod_mod,
        aux_mod p r (h % p) hr (Nat.mod_lt _ hp0)]
      exact hn (h % p) ⟨h, hh, rfl⟩
  have hsub : bad ⊆ range p := fun x hx => by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hp0)
  have hfilt : ((range p).filter fun r => ∀ h ∈ H, Nat.Coprime (r + h) p) = range p \ bad := by
    ext r
    simp only [mem_filter, mem_range, mem_sdiff]
    constructor
    · rintro ⟨hr, h⟩; exact ⟨hr, (key r hr).mp h⟩
    · rintro ⟨hr, h⟩; exact ⟨hr, (key r hr).mpr h⟩
  have hbad : bad.card = nu p H := by
    unfold nu
    apply card_image_of_injOn
    intro u hu v hv huv
    obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_coe.mp hu)
    obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_coe.mp hv)
    exact aux_inj p _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) huv
  rw [hfilt, card_sdiff_of_subset hsub, card_range, hbad]

/-- koło `W = ∏ p`: liczba `n mod W`, dla których wszystkie `n + h` (h ∈ H) są względnie
pierwsze z `W`, to `∏ (p − ν_p(H))`. -/
theorem count_W (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime) (H : Finset ℕ) :
    ((range (∏ p ∈ ps, p)).filter fun n => ∀ h ∈ H, Nat.Coprime (n + h) (∏ p ∈ ps, p)).card =
      ∏ p ∈ ps, (p - nu p H) := by
  induction ps using Finset.induction_on with
  | empty => simp
  | @insert p ps hp ih =>
    have hpp : p.Prime := hps p (mem_insert_self p ps)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (mem_insert_of_mem hq)
    rw [prod_insert hp, prod_insert hp]
    have hcop : Nat.Coprime p (∏ q ∈ ps, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hpp (hps' q hq)).mpr (fun h => hp (h ▸ hq))
    have hf : ((range (p * ∏ q ∈ ps, q)).filter fun n =>
        ∀ h ∈ H, Nat.Coprime (n + h) (p * ∏ q ∈ ps, q)) =
        (range (p * ∏ q ∈ ps, q)).filter fun n => (fun r => ∀ h ∈ H, Nat.Coprime (r + h) p) (n % p) ∧
          (fun r => ∀ h ∈ H, Nat.Coprime (r + h) (∏ q ∈ ps, q)) (n % ∏ q ∈ ps, q) := by
      apply filter_congr
      intro n _
      simp only
      constructor
      · intro h
        exact ⟨fun x hx => (coprime_add_mod _ _ _).mp (Nat.coprime_mul_iff_right.mp (h x hx)).1,
          fun x hx => (coprime_add_mod _ _ _).mp (Nat.coprime_mul_iff_right.mp (h x hx)).2⟩
      · rintro ⟨h1, h2⟩ x hx
        exact Nat.coprime_mul_iff_right.mpr
          ⟨(coprime_add_mod _ _ _).mpr (h1 x hx), (coprime_add_mod _ _ _).mpr (h2 x hx)⟩
    rw [hf, crt_count p _ hcop (fun r => ∀ h ∈ H, Nat.Coprime (r + h) p)
      (fun r => ∀ h ∈ H, Nat.Coprime (r + h) (∏ q ∈ ps, q)), prime_count p hpp H, ih hps']

theorem expand (I : Finset ℕ) (b : ℕ → ℤ) :
    ∏ j ∈ I, (1 - b j) = ∑ J ∈ I.powerset, (-1 : ℤ) ^ J.card * ∏ j ∈ J, b j := by
  have := Finset.prod_add (fun j => -b j) (fun _ => (1 : ℤ)) I
  simp only [prod_const_one, mul_one, prod_neg] at this
  rw [← this]
  exact prod_congr rfl (fun j _ => by ring)

/-- **I-02.10 — pętla.** Wzór włączeń i wyłączeń liczy odstępy dokładnie w każdym kole:
dla każdego skończonego zbioru liczb pierwszych `ps` i każdego `g ≥ 1` liczba odstępów długości
`g` w pełnym obiegu koła `W = ∏ ps` równa się sumie po `J ⊆ {1, …, g − 1}` ze znakiem
`(−1)^|J|` iloczynów `∏ (p − ν_p({0, g} ∪ J))`. -/
theorem I_02_10_petla (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime) (g : ℕ) (_hg : 0 < g) :
    (Mbezp (∏ p ∈ ps, p) g : ℤ) = Mwzor ps g := by
  set W := ∏ p ∈ ps, p with hW
  have step1 : ∀ n, (if (Nat.Coprime n W ∧ Nat.Coprime (n + g) W ∧
      ∀ j ∈ Finset.Ioo 0 g, ¬ Nat.Coprime (n + j) W) then (1 : ℤ) else 0) =
      ∑ J ∈ (Finset.Ioo 0 g).powerset, (-1 : ℤ) ^ J.card *
        (if (∀ h ∈ insert 0 (insert g J), Nat.Coprime (n + h) W) then 1 else 0) := by
    intro n
    have hneg : ∀ j, (1 - if Nat.Coprime (n + j) W then (1 : ℤ) else 0) =
        if ¬ Nat.Coprime (n + j) W then 1 else 0 := by
      intro j; split_ifs <;> simp
    have e1 : (if (Nat.Coprime n W ∧ Nat.Coprime (n + g) W ∧
        ∀ j ∈ Finset.Ioo 0 g, ¬ Nat.Coprime (n + j) W) then (1 : ℤ) else 0) =
        (if (Nat.Coprime n W ∧ Nat.Coprime (n + g) W) then 1 else 0) *
          ∏ j ∈ Finset.Ioo 0 g, (1 - if Nat.Coprime (n + j) W then 1 else 0) := by
      rw [prod_congr rfl (fun j _ => hneg j), prod_boole]
      split_ifs <;> first | (simp; done) | (exfalso; tauto)
    rw [e1, expand, mul_sum]
    refine sum_congr rfl (fun J _ => ?_)
    rw [prod_boole]
    simp only [forall_mem_insert, add_zero]
    split_ifs <;> first | (simp; done) | (exfalso; tauto)
  unfold Mbezp Mwzor
  rw [natCast_card_filter, sum_congr rfl (fun n _ => step1 n), sum_comm]
  refine sum_congr rfl (fun J _ => ?_)
  rw [← mul_sum, ← natCast_card_filter, count_W ps hps, Nat.cast_prod]
  congr 1
  refine prod_congr rfl (fun p hp => ?_)
  rw [Nat.cast_sub (nu_le p (hps p hp).pos _)]

end KoloWzor

/-- rzut `k`: wskazówka `β + k·α` (w obrotach) w okienku `[0, ½)`. -/
noncomputable def rzut (α β : ℝ) (k : ℕ) : Bool := decide (Int.fract (β + k * α) < 1 / 2)

/-- układy `n` kolejnych rzutów, które się pojawiają. -/
def uklady (α β : ℝ) (n : ℕ) : Set (Fin n → Bool) :=
  {w | ∃ i : ℕ, ∀ j : Fin n, rzut α β (i + j) = w j}

theorem fract_fract_add (a b : ℝ) : Int.fract (Int.fract a + b) = Int.fract (a + b) := by
  have : Int.fract a + b = (a + b) - (⌊a⌋ : ℝ) := by rw [← Int.self_sub_floor]; ring
  rw [this, Int.fract_sub_intCast]

/-- między dwoma punktami cięcia odczyt okienka się nie zmienia. -/
theorem okienko_stale (x y s : ℝ) (hxy : x ≤ y) (hx0 : 0 ≤ x) (hy1 : y < 1)
    (h1 : ∀ t, x < t → t ≤ y → t ≠ Int.fract (-s))
    (h2 : ∀ t, x < t → t ≤ y → t ≠ Int.fract (1 / 2 - s)) :
    (Int.fract (x + s) < 1 / 2 ↔ Int.fract (y + s) < 1 / 2) := by
  have hfl : ⌊y + s⌋ = ⌊x + s⌋ := by
    by_contra hne
    have hle : ⌊x + s⌋ ≤ ⌊y + s⌋ := Int.floor_mono (by linarith)
    have hlt : ⌊x + s⌋ + 1 ≤ ⌊y + s⌋ := by omega
    have hk1 : x + s < (⌊x + s⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + s)
    have hk2 : ((⌊x + s⌋ + 1 : ℤ) : ℝ) ≤ (⌊y + s⌋ : ℝ) := by exact_mod_cast hlt
    have hk3 : (⌊y + s⌋ : ℝ) ≤ y + s := Int.floor_le (y + s)
    push_cast at hk2
    apply h1 ((⌊x + s⌋ : ℝ) + 1 - s) (by linarith) (by linarith)
    have e : -s = ((⌊x + s⌋ : ℝ) + 1 - s) - ((⌊x + s⌋ + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [e, Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  have hfy : Int.fract (y + s) = Int.fract (x + s) + (y - x) := by
    rw [← Int.self_sub_floor, ← Int.self_sub_floor, hfl]; ring
  constructor
  · intro hx
    by_contra hy
    push Not at hy
    apply h2 (x + (1 / 2 - Int.fract (x + s))) (by linarith) (by linarith)
    have e : (1 / 2 : ℝ) - s = (x + (1 / 2 - Int.fract (x + s))) - (⌊x + s⌋ : ℝ) := by
      rw [← Int.self_sub_floor]; ring
    have hf0 := Int.fract_nonneg (x + s)
    have hfe : Int.fract (x + (1 / 2 - Int.fract (x + s))) = x + (1 / 2 - Int.fract (x + s)) :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [e, Int.fract_sub_intCast, hfe]
  · intro hy
    rw [hfy] at hy
    linarith

theorem II_08_8_petla (α β : ℝ) (n : ℕ) (hn : 0 < n) : (uklady α β n).ncard ≤ 2 * n := by
  classical
  let wd : ℝ → Fin n → Bool := fun t j => decide (Int.fract (t + (j : ℕ) * α) < 1 / 2)
  let C : Finset ℝ := ((Finset.range n).image fun j : ℕ => Int.fract (-((j : ℝ) * α))) ∪
    ((Finset.range n).image fun j : ℕ => Int.fract (1 / 2 - (j : ℝ) * α))
  have hC : C.card ≤ 2 * n := by
    calc C.card ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ n + n := add_le_add (Finset.card_image_le.trans (by simp))
          (Finset.card_image_le.trans (by simp))
      _ = 2 * n := by ring
  have hC01 : ∀ c ∈ C, 0 ≤ c := by
    intro c hc
    simp only [C, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> exact Int.fract_nonneg _
  have h0C : (0 : ℝ) ∈ C := by
    simp only [C, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl ⟨0, hn, by simp⟩
  -- słowo jest stałe między punktami cięcia
  have hconst : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 → (∀ c ∈ C, ¬ (x < c ∧ c ≤ y)) →
      wd x = wd y := by
    intro x y hx0 hxy hy1 hno
    funext j
    simp only [wd]
    apply decide_eq_decide.mpr
    apply okienko_stale x y _ hxy hx0 hy1
    · intro t ht1 ht2 heq
      apply hno t _ ⟨ht1, ht2⟩
      simp only [C, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inl ⟨j, j.isLt, heq.symm⟩
    · intro t ht1 ht2 heq
      apply hno t _ ⟨ht1, ht2⟩
      simp only [C, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inr ⟨j, j.isLt, heq.symm⟩
  have hsub : uklady α β n ⊆ ↑(C.image wd) := by
    rintro w ⟨i, hi⟩
    set x := Int.fract (β + (i : ℝ) * α)
    have hx0 : 0 ≤ x := Int.fract_nonneg _
    have hx1 : x < 1 := Int.fract_lt_one _
    have hw : w = wd x := by
      funext j
      rw [← hi j]
      simp only [rzut, wd, x]
      rw [fract_fract_add]
      congr 3
      push_cast; ring
    have hne : (C.filter (· ≤ x)).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0C, hx0⟩⟩
    set c := (C.filter (· ≤ x)).max' hne
    have hcmem := Finset.max'_mem _ hne
    rw [Finset.mem_filter] at hcmem
    have hmax : ∀ c' ∈ C, ¬ (c < c' ∧ c' ≤ x) := by
      rintro c' hc' ⟨h1, h2⟩
      have := Finset.le_max' (C.filter (· ≤ x)) c' (Finset.mem_filter.mpr ⟨hc', h2⟩)
      linarith
    rw [hw, ← hconst c x (hC01 c hcmem.1) hcmem.2 hx1 hmax]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hcmem.1)
  calc (uklady α β n).ncard ≤ (↑(C.image wd) : Set (Fin n → Bool)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (C.image wd).card := Set.ncard_coe_finset _
    _ ≤ C.card := Finset.card_image_le
    _ ≤ 2 * n := hC


/-- **II-08.8 — pętla, n = 8.** Najwyżej 16 układów ośmiu kolejnych rzutów (z 256 możliwych). -/
theorem II_08_8_petla_n8 (α β : ℝ) : (uklady α β 8).ncard ≤ 16 :=
  II_08_8_petla α β 8 (by norm_num)
end LekcjaModulo.Petla.P1

#print axioms LekcjaModulo.Petla.P1.I_04_24_petla
#print axioms LekcjaModulo.Petla.P1.I_03_12_petla
#print axioms LekcjaModulo.Petla.P1.II_07_16_petla
#print axioms LekcjaModulo.Petla.P1.II_07_12_petla
#print axioms LekcjaModulo.Petla.P1.II_06_18_petla
#print axioms LekcjaModulo.Petla.P1.II_07_5_petla
#print axioms LekcjaModulo.Petla.P1.II_06_10_petla
#print axioms LekcjaModulo.Petla.P1.rzad65539
#print axioms LekcjaModulo.Petla.P1.II_06_8_petla
#print axioms LekcjaModulo.Petla.P1.II_06_8_petla_2_31
#print axioms LekcjaModulo.Petla.P1.II_06_14_petla
#print axioms LekcjaModulo.Petla.P1.II_05_5_petla
#print axioms LekcjaModulo.Petla.P1.talie_pelne
#print axioms LekcjaModulo.Petla.P1.II_05_5_petla_wszystkie
#print axioms LekcjaModulo.Petla.P1.I_02_10_petla
#print axioms LekcjaModulo.Petla.P1.II_08_8_petla
#print axioms LekcjaModulo.Petla.P1.II_08_8_petla_n8
