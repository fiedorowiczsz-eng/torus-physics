/-
# „Lekcja modulo” — Epilog „Egzamin” i Dodatki A–D (szkic.md, linie 1750–2157)

Formalizacja przejść MAT / NUM / MODEL. Numeracja linii po dopisaniu 10 linii do prologu.
Mapa: `lean-przejscia/czesc-4-5-epilog-dodatki.md`. Bez `sorry`/`admit`/własnych aksjomatów.
Rachunki liczbowe idą przez `decide +kernel` (jądro Lean, bez `native_decide`).
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Tactic.NormNum.Prime

open Real

namespace LekcjaModulo.EpilogDodatki

/-! ## Epilog. Arkusz odpowiedzi i rachunek całej książki -/

/-- **E-1** (l. 1762, 1775) „liczba pierwsza to nawinięcie, którego nie da się złożyć z
mniejszych … nawinięcie stopnia p jest nierozkładalne dokładnie wtedy, gdy p jest pierwsza”.

MODEL: okrąg = ℝ/ℤ, nawinięcie stopnia `d` to `x ↦ d·x (mod 1)`. Złożenie nawinięć `a` i `b` to
`x ↦ a·(b·x)`. Udowodnione dla każdego `n ≥ 2`: `n` jest pierwsza ⟺ nawinięcia stopnia `n` nie da
się zapisać jako złożenia dwóch nawinięć stopni ≥ 2 (równość jako odwzorowań okręgu, tzn. modulo
pełne obroty). -/
theorem E_1 (n : ℕ) (hn : 2 ≤ n) :
    Nat.Prime n ↔ ¬ ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧
      ∀ x : ℝ, ∃ k : ℤ, (n : ℝ) * x - (a : ℝ) * ((b : ℝ) * x) = k := by
  -- jeśli dwa nawinięcia są równe jako odwzorowania okręgu, to mają ten sam stopień
  have deg : ∀ m : ℤ, (∀ x : ℝ, ∃ k : ℤ, (m : ℝ) * x = k) → m = 0 := by
    intro m h
    by_contra hm
    obtain ⟨k, hk⟩ := h (1 / (2 * m))
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp at hk
    have : (1 : ℤ) = 2 * k := by exact_mod_cast hk
    omega
  constructor
  · rintro hp ⟨a, b, ha, hb, h⟩
    have hab : (n : ℤ) - a * b = 0 := deg _ (fun x => by
      obtain ⟨k, hk⟩ := h x; exact ⟨k, by push_cast; linarith⟩)
    have : n = a * b := by omega
    exact Nat.not_prime_mul (by omega) (by omega) (this ▸ hp)
  · intro h
    by_contra hp
    obtain ⟨m, hm, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 hn hp
    obtain ⟨c, rfl⟩ := hm
    apply h
    refine ⟨m, c, hm2, ?_, fun x => ⟨0, by push_cast; ring⟩⟩
    by_contra hc
    interval_cases c <;> omega

/-- **E-2** (l. 1762, 1776; słowniczek l. 1905) „pięć jest nierozkładalne na okręgu, a pęka, gdy
dopuścisz ćwierćobrót … 5 = (2 + i)(2 − i)”.

Udowodnione: 5 jest pierwsza w ℕ; w liczbach całkowitych Gaussa `5 = (2+i)(2−i)`, a żaden z
czynników nie jest odwracalny (norma 5 ≠ 1). -/
theorem E_2 :
    Nat.Prime 5 ∧ (⟨2, 1⟩ : GaussianInt) * ⟨2, -1⟩ = 5 ∧
    ¬ IsUnit (⟨2, 1⟩ : GaussianInt) ∧ ¬ IsUnit (⟨2, -1⟩ : GaussianInt) := by
  refine ⟨by norm_num, by decide, ?_, ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff' (by norm_num)]; decide
  · rw [← Zsqrtd.norm_eq_one_iff' (by norm_num)]; decide

/-- **E-5** (l. 1778, 1921) „oś ½ to lustro znane od Riemanna” — równanie funkcyjne:
`Λ(1 − s) = Λ(s)` dla uzupełnionej dzety. Mathlib: `completedRiemannZeta_one_sub`. -/
theorem E_5 (s : ℂ) : completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

/-- **E-7.1** (l. 1799) „z obracającej się wskazówki wychodzi tylko 16 z 256 układów ośmiu
rzutów” — arytmetyka: `2·8 = 16`, `2⁸ = 256`. (Samo twierdzenie o `2n` słowach — 🧱, patrz mapa.) -/
theorem E_7_1 : 2 * 8 = 16 ∧ 2 ^ 8 = 256 := by norm_num

/-- **E-8** (l. 1845) „pętle na okręgu układają się same w ciąg: obieg raz, dwa razy, trzy razy,
w jedną albo w drugą stronę, i żadnej z tych pętli nie da się przerobić na inną bez rozcinania.
To są dokładnie liczby całkowite”. Mathlib: grupa podstawowa okręgu ≅ ℤ
(`AddCircle.windingNumberIso`). -/
noncomputable def E_8 (p : ℝ) [Fact (0 < p)] (x : AddCircle p) :
    FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ :=
  AddCircle.windingNumberIso x

/-- **E-9** (l. 1857) „pierścienie z dwoma, sześcioma, dziesięcioma takimi elektronami, ogólnie
z liczbą o dwa większą od wielokrotności czwórki … elektrony zapełniają pełne piętra”.

MODEL (Hückel): fale na pierścieniu numerowane `k ∈ ℤ`; energia zależy od `cos(2πk/N)`, więc fale
`k` i `−k` mają tę samą energię (piętro). Pełne piętra `|k| ≤ m` mieszczą `2m+1` fal, po 2
elektrony (spin): `4m + 2`. -/
theorem E_9 (m : ℕ) (N : ℝ) (k : ℤ) :
    2 * (Finset.Icc (-(m : ℤ)) m).card = 4 * m + 2 ∧
    Real.cos (2 * π * k / N) = Real.cos (2 * π * (-k : ℤ) / N) := by
  constructor
  · rw [Int.card_Icc]; omega
  · rw [show 2 * π * ((-k : ℤ) : ℝ) / N = -(2 * π * k / N) by push_cast; ring, Real.cos_neg]

/-! ## Dodatek A. Słowniczek -/

/-- **A-1** (l. 1875) „17 ≡ 5 (mod 12)”. -/
theorem A_1 : (17 : ZMod 12) = 5 := by decide

/-- **A-3** (l. 1881) Charakter Dirichleta: „mnożenie liczb staje się składaniem obrotów”.
Mathlib: `ZMod.χ₄` jest charakterem multiplikatywnym (`MulChar.map_mul`). -/
theorem A_3 (a b : ZMod 4) : ZMod.χ₄ (a * b) = ZMod.χ₄ a * ZMod.χ₄ b := ZMod.χ₄.map_mul a b

/-- **A-6** (l. 1887) „Dzięki temu, że każda liczba składa się z pierwszych w jeden sposób, dzeta
»słyszy« liczby pierwsze” — iloczyn Eulera. Mathlib: `riemannZeta_eulerProduct_tprod`. -/
theorem A_6 (s : ℂ) (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = riemannZeta s :=
  riemannZeta_eulerProduct_tprod hs

/-- **A-7** (l. 1889) Funkcja β: „Jej znaki zapisują, które liczby pierwsze pękają na kratce
Gaussa.” Mathlib: liczba pierwsza `p` pozostaje pierwsza w ℤ[i] ⟺ `p ≡ 3 (mod 4)`
(`GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`); dla `p ≢ 3 (mod 4)` mamy
`p = a² + b²` (`Nat.Prime.sq_add_sq`, Fermat). -/
theorem A_7 (p : ℕ) [hp : Fact p.Prime] :
    (Prime (p : GaussianInt) ↔ p % 4 = 3) ∧ (p % 4 ≠ 3 → ∃ a b : ℕ, a ^ 2 + b ^ 2 = p) :=
  ⟨GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p, fun h => Nat.Prime.sq_add_sq h⟩

/-- **A-10** (l. 1901) „Kot Arnolda. Mapa, która przekształca kwadratową kratę ze sklejonymi
brzegami samą w siebie: (x, y) ↦ (2x + y, x + y) modulo N” — to bijekcja (odwrotna:
`(x, y) ↦ (x − y, −x + 2y)`). -/
theorem A_10 (N : ℕ) (x y : ZMod N) :
    ((2 * x + y) - (x + y), -(2 * x + y) + 2 * (x + y)) = (x, y) ∧
    (2 * (x - y) + (-x + 2 * y), (x - y) + (-x + 2 * y)) = (x, y) := by
  constructor <;> ext <;> simp <;> ring

/-- **A-13** (l. 1907) „i · i = −1”. Mathlib: `Complex.I_mul_I`. -/
theorem A_13 : Complex.I * Complex.I = -1 := Complex.I_mul_I

/-- **A-15** (l. 1917) „Okno pewności. Przedział od następnej liczby pierwszej q do q²: tam
każda liczba, która przetrwała sito, jest na pewno pierwsza.”

Udowodnione: jeśli `2 ≤ n < q²` i żadna liczba pierwsza `p < q` nie dzieli `n`, to `n` jest
pierwsza. -/
theorem A_15 (q n : ℕ) (hn : 2 ≤ n) (hq : n < q ^ 2)
    (hs : ∀ p, p.Prime → p < q → ¬ p ∣ n) : n.Prime := by
  by_contra hp
  have h1 := Nat.minFac_sq_le_self (by omega) hp
  have h2 : q ≤ n.minFac := by
    by_contra h
    exact hs _ (Nat.minFac_prime (by omega)) (by omega) (Nat.minFac_dvd n)
  have : q ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h2 2
  omega

/-! ## Dodatek B. Skąd liczby — rachunki -/

/-- **D-B.1** (l. 1957) „spotkanie wskazówek o 1:05:27 (12/11 godziny)”:
`12/11 h = 1 h 5 min 300/11 s` i `27 < 300/11 < 28`. -/
theorem DB_1 : (12 : ℚ) / 11 = 1 + 5 / 60 + (300 / 11) / 3600 ∧
    (27 : ℚ) < 300 / 11 ∧ (300 : ℚ) / 11 < 28 := by norm_num

/-- **D-B.2** (l. 1958) „11 spotkań w 12 godzin”: spotkania w chwilach `12k/11` h; w `[0, 12)`
mieści się dokładnie 11 takich `k`. -/
theorem DB_2 : ((Finset.range 100).filter (fun k => 12 * k < 12 * 11)).card = 11 := by decide

/-- **D-B.3** (l. 1959) koło 30: ocalałe 1, 7, 11, 13, 17, 19, 23, 29, odstępy 6, 4, 2, 4, 2, 4,
6, 2 (ostatni do 31). -/
theorem DB_3 :
    (List.range 30).filter (fun k => Nat.gcd k 30 = 1) = [1, 7, 11, 13, 17, 19, 23, 29] ∧
    [7 - 1, 11 - 7, 13 - 11, 17 - 13, 19 - 17, 23 - 19, 29 - 23, 31 - 29] = [6, 4, 2, 4, 2, 4, 6, 2] := by
  decide

/-- reszty względnie pierwsze z 210. -/
def kolo210 : List ℕ := (List.range 210).filter (fun k => Nat.gcd k 210 = 1)

/-- odstępy na kole 210 (z zawinięciem: od 209 do 211). -/
def odstepy210 : List ℕ :=
  (List.zipWith (fun a b => b - a) kolo210 (kolo210.tail ++ [211]))

/-- **D-B.4** (l. 1960) „koło 210: 48 kandydatów; odstępy 2, 4, 6, 8, 10 w liczbie 15, 15, 14,
2, 2”. -/
theorem DB_4 : kolo210.length = 48 ∧ odstepy210.count 2 = 15 ∧ odstepy210.count 4 = 15 ∧
    odstepy210.count 6 = 14 ∧ odstepy210.count 8 = 2 ∧ odstepy210.count 10 = 2 := by
  decide +kernel

/-- **D-B.6** (l. 1962) „bliźniaki: 4 pary w oknie 7–48, 8 par w oknie 11–120”. -/
theorem DB_6 :
    ((List.range 49).filter (fun a => 7 ≤ a ∧ a + 2 ≤ 48 ∧ a.Prime ∧ (a + 2).Prime)).length = 4 ∧
    ((List.range 121).filter (fun a => 11 ≤ a ∧ a + 2 ≤ 120 ∧ a.Prime ∧ (a + 2).Prime)).length = 8 := by
  decide +kernel

/-- **D-B.8** (l. 1964) „1, 4, 9, 16 na rys. 3.2” — kwadraty `d²` dla `d = 1..4`. -/
theorem DB_8 : (List.range 4).map (fun d => (d + 1) ^ 2) = [1, 4, 9, 16] := by decide

/-- **D-B.9** (l. 1965) „strzałka 2 + i: … długość √5” — kwadrat długości 5. (Kąt ≈ 26,6° — 🧱.) -/
theorem DB_9 : Complex.normSq (2 + Complex.I) = 5 := by
  simp [Complex.normSq_apply]; norm_num

/-- **D-B.10** (l. 1966) „(2 ± i)³ = 2 ± 11i, suma 4 (Bombelli)”. -/
theorem DB_10 : (⟨2, 1⟩ : GaussianInt) ^ 3 = ⟨2, 11⟩ ∧ (⟨2, -1⟩ : GaussianInt) ^ 3 = ⟨2, -11⟩ ∧
    (⟨2, 11⟩ : GaussianInt) + ⟨2, -11⟩ = 4 := by
  decide

/-- **D-B.11** (l. 1967) „sumy dwóch kwadratów 0, 1, 2, 4, 5, 8, 9, 10…” (do 10). -/
theorem DB_11 :
    (List.range 11).filter (fun n => (List.range 4).any fun a => (List.range 4).any fun b =>
      a ^ 2 + b ^ 2 == n) = [0, 1, 2, 4, 5, 8, 9, 10] := by
  decide

/-- **D-B.12** (l. 1968) „kolumna siódemki: 6 pierwszych od 7 do 157; 259, 289, 319 złożone”
(7, 37, 67, 97, 127, 157 pierwsze; 259 = 7·37, 289 = 17², 319 = 11·29). -/
theorem DB_12 : Nat.Prime 7 ∧ Nat.Prime 37 ∧ Nat.Prime 67 ∧ Nat.Prime 97 ∧ Nat.Prime 127 ∧
    Nat.Prime 157 ∧ 259 = 7 * 37 ∧ 289 = 17 * 17 ∧ 319 = 11 * 29 := by
  norm_num

/-- **D-B.13** (l. 1974) „talia 52 kart: ≈ 8·10⁶⁷ ułożeń (68 cyfr); 52! = 8,07·10⁶⁷”. -/
theorem DB_13 : 8065 * 10 ^ 64 ≤ Nat.factorial 52 ∧ Nat.factorial 52 < 8066 * 10 ^ 64 ∧
    10 ^ 67 ≤ Nat.factorial 52 ∧ Nat.factorial 52 < 10 ^ 68 := by
  decide +kernel

/-- **D-B.14** (l. 1975) „pasjans »Zegar«: szansa 1/13 = 7,69%” — arytmetyka. -/
theorem DB_14 : (0.0769 : ℚ) < 1 / 13 ∧ (1 : ℚ) / 13 < 0.077 := by norm_num

/-- środkowy kwadrat dla liczb czterocyfrowych. -/
def srodek (x : ℕ) : ℕ := (x * x / 100) % 10000

/-- **D-B.16** (l. 1977–1978) „środkowy kwadrat: 2137² = 4 566 769, potem 5667, 1148, 3179,
1060, 1236 … start 2137: pętla 4100 → 8100 → 6100 → 2100 po 43 krokach”. -/
theorem DB_16 :
    2137 ^ 2 = 4566769 ∧
    (List.range 6).map (fun k => srodek^[k + 1] 2137) = [5667, 1148, 3179, 1060, 1236, 5276] ∧
    srodek^[43] 2137 = 4100 ∧ srodek 4100 = 8100 ∧ srodek 8100 = 6100 ∧ srodek 6100 = 2100 ∧
    srodek 2100 = 4100 ∧
    ((List.range 43).map (fun k => srodek^[k] 2137)).all (fun x => x ∉ [4100, 8100, 6100, 2100]) := by
  decide +kernel

/-- **D-B.18** (l. 1980) „Java: 2⁴⁸ ≈ 281 bilionów stanów, 16 ukrytych bitów, 2¹⁶ = 65 536”. -/
theorem DB_18 : 2 ^ 48 = 281474976710656 ∧ 48 - 32 = 16 ∧ 2 ^ 16 = 65536 := by norm_num

/-- **D-B.19** (l. 1981) „RANDU: 65 539 = 2¹⁶ + 3, modulo 2³¹, każda liczba = 6 · poprzednia −
9 · jeszcze wcześniejsza”: `a² ≡ 6a − 9 (mod 2³¹)`, więc `x_{k+2} = 6x_{k+1} − 9x_k`. -/
theorem DB_19 : 65539 = 2 ^ 16 + 3 ∧
    ∀ x : ZMod (2 ^ 31), (65539 : ZMod (2 ^ 31)) * (65539 * x) = 6 * (65539 * x) - 9 * x := by
  refine ⟨by norm_num, fun x => ?_⟩
  have h : (65539 : ZMod (2 ^ 31)) * 65539 = 6 * 65539 - 9 := by decide
  linear_combination x * h

/-- **D-B.20** (l. 1982) „Mersenne Twister: okres 2¹⁹⁹³⁷ − 1 (6002 cyfry)” oraz rozmiar stanu
624 słów 32-bitowych bez 31 bitów = 19 937 bitów. -/
theorem DB_20 : 10 ^ 6001 ≤ 2 ^ 19937 - 1 ∧ 2 ^ 19937 - 1 < 10 ^ 6002 ∧ 624 * 32 - 31 = 19937 := by
  decide +kernel

/-- **D-B.21** (l. 1983) „podwajanie fazy: start 0,1 daje zero po 55 krokach”.

MODEL: liczba zmiennoprzecinkowa (binary64) najbliższa 0,1 to `m/2⁵⁵` z nieparzystym
`m = 3602879701896397` (|m/2⁵⁵ − 1/10| < 2⁻⁵⁷, pół jednostki ostatniego miejsca). Podwajanie
modulo 1 mnoży licznik przez 2 modulo 2⁵⁵: zero pojawia się dokładnie w kroku 55. -/
theorem DB_21 :
    |(3602879701896397 : ℚ) / 2 ^ 55 - 1 / 10| < 1 / 2 ^ 57 ∧ 3602879701896397 % 2 = 1 ∧
    (∀ k < 55, 3602879701896397 * 2 ^ k % 2 ^ 55 ≠ 0) ∧ 3602879701896397 * 2 ^ 55 % 2 ^ 55 = 0 := by
  refine ⟨by norm_num [abs_of_pos], by norm_num, by decide +kernel, by norm_num⟩

/-! ### Kot Arnolda: okresy (l. 1984–1986) -/

/-- szybkie potęgowanie (z paliwem `f`), używane do rachunków w jądrze. -/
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

/-- macierz kota Arnolda modulo `N`. -/
def kot (N : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) := !![2, 1; 1, 1]

/-- **D-B.22** (l. 1984) „kot Arnolda na kracie 89 × 89: odwrócony obraz po 11 krokach, powrót
po 22” — `A¹¹ = −I` (obrót o pół obrotu, czyli obraz odwrócony), a rząd `A` modulo 89 to 22. -/
theorem DB_22 : kot 89 ^ 11 = -1 ∧ orderOf (kot 89) = 22 := by
  have h11 : kot 89 ^ 11 = -1 := by rw [← powF_eq _ 4 11 (by norm_num)]; decide +kernel
  refine ⟨h11, orderOf_eq_of_pow_and_pow_div_prime ?_ ?_⟩
  · rw [← powF_eq _ 5 22 (by norm_num)]; decide +kernel
  · intro q hq hd
    have : q = 2 ∨ q = 11 := by
      have h22 : (22 : ℕ) = 2 * 11 := by norm_num
      rw [h22] at hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
    rcases this with rfl | rfl
    · rw [← powF_eq _ 5 _ (by norm_num)]; decide +kernel
    · rw [← powF_eq _ 5 _ (by norm_num)]; decide +kernel

/-- iteracja kota modulo `N` na czwórkach liczb: `true`, jeśli w ciągu `f` kroków pojawi się
macierz jednostkowa. -/
def kotIter (N : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ → Bool
  | 0, _ => false
  | f + 1, (a, b, c, d) =>
    if (a, b, c, d) = (1 % N, 0, 0, 1 % N) then true
    else kotIter N f ((2 * a + b) % N, (a + b) % N, (2 * c + d) % N, (c + d) % N)

/-- **D-B.23** (l. 1985) „okres kota ≤ 3N; dla krat do 2000 × 2000 nigdy ponad 3N”.

Sprawdzone w jądrze Lean dla wszystkich krat `N ≤ 400`: wśród potęg `A¹, …, A^{3N}` modulo `N`
jest macierz jednostkowa (więc okres ≤ 3N). Ogólne twierdzenie (Dyson–Falk 1992) i zakres do
2000 — 🧱 (patrz mapa). -/
theorem DB_23 : ∀ N < 401, 0 < N → kotIter N (3 * N) (2 % N, 1 % N, 1 % N, 1 % N) = true := by
  decide +kernel

/-- liczba pierwsza Mersenne’a `2⁶¹ − 1`. -/
abbrev P61 : ℕ := 2 ^ 61 - 1

/-- **D-B.24** (l. 1986) „krata o boku p = 2⁶¹ − 1: okres = (p − 1)/18 = 128 102 389 400 760 775
(18 cyfr); orbita obejmuje ≈ 2,4 · 10⁻²⁰ kraty, czyli mniej niż jeden punkt na 10¹⁹”.

Udowodnione: rząd macierzy kota modulo `p` to dokładnie `(p−1)/18 = 128 102 389 400 760 775`
(`orderOf_eq_of_pow_and_pow_div_prime` + rachunek potęg w jądrze); ta liczba ma 18 cyfr;
`n/p² ∈ (2,4·10⁻²⁰; 2,5·10⁻²⁰)` i `n·10¹⁹ < p²`. -/
theorem DB_24 :
    (P61 - 1) / 18 = 128102389400760775 ∧
    orderOf (kot P61) = 128102389400760775 ∧
    10 ^ 17 ≤ 128102389400760775 ∧ 128102389400760775 < 10 ^ 18 ∧
    (2.4e-20 : ℚ) < 128102389400760775 / (P61 : ℚ) ^ 2 ∧
    (128102389400760775 : ℚ) / (P61 : ℚ) ^ 2 < 2.5e-20 ∧
    128102389400760775 * 10 ^ 19 < P61 ^ 2 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel
  · intro q hq hd
    have hn : (128102389400760775 : ℕ) = 5 * 5 * 7 * 11 * 13 * 31 * 41 * 61 * 151 * 331 * 1321 := by
      norm_num
    rw [hn] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    have pr : ∀ r : ℕ, r.Prime → q ∣ r → q = r := fun r hr h =>
      (Nat.prime_dvd_prime_iff_eq hq hr).mp h
    rcases hd with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · rw [pr 5 (by norm_num) h]; rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel
    · rw [pr 5 (by norm_num) h]; rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel
    · rw [pr 7 (by norm_num) h]; rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel
    · rw [pr 11 (by norm_num) h]; rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel
    · rw [pr 13 (by norm_num) h]; rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel
    · rw [pr 31 (by norm_num) h]; rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel
    · rw [pr 41 (by norm_num) h]; rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel
    · rw [pr 61 (by norm_num) h]; rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel
    · rw [pr 151 (by norm_num) h]; rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel
    · rw [pr 331 (by norm_num) h]; rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel
    · rw [pr 1321 (by norm_num) h]; rw [← powF_eq _ 64 _ (by norm_num)]; decide +kernel

/-- liczba punktów kraty ℤ² na okręgu `a² + b² = n` (wystarczy `|a|, |b| ≤ 3` dla `n ≤ 8`). -/
def r2 (n : ℤ) : ℕ :=
  let L : List ℤ := [-3, -2, -1, 0, 1, 2, 3]
  ((L.flatMap fun a => L.map fun b => a ^ 2 + b ^ 2).filter (· == n)).length

/-- **D-B.30** (l. 2000) „energia 1, 2, 5 ma 4, 4, 8 drgań; energii 3 nie ma żadne”. Ograniczenie
`|a|, |b| ≤ 3` nic nie gubi: gdy `a² + b² ≤ 8`, to `|a|, |b| ≤ 2`. -/
theorem DB_30 : r2 1 = 4 ∧ r2 2 = 4 ∧ r2 5 = 8 ∧ r2 3 = 0 ∧
    ∀ a b : ℤ, a ^ 2 + b ^ 2 ≤ 8 → -3 ≤ a ∧ a ≤ 3 ∧ -3 ≤ b ∧ b ≤ 3 := by
  refine ⟨by decide, by decide, by decide, by decide, fun a b h => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b]

/-- **D-B.31** (l. 2002) „β(1) = π/4 (szereg Leibniza)”. Mathlib: `Real.tendsto_sum_pi_div_four`. -/
theorem DB_31 : Filter.Tendsto (fun k => ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * i + 1))
    Filter.atTop (nhds (π / 4)) := Real.tendsto_sum_pi_div_four

/-- liczba punktów kraty ℤ⁴ na sferze `x₁² + … + x₄² = N` (wystarczy `|xᵢ| ≤ 3` dla `N ≤ 15`). -/
def r4 (n : ℤ) : ℕ :=
  let L : List ℤ := [-3, -2, -1, 0, 1, 2, 3]
  ((L.flatMap fun a => L.flatMap fun b => L.flatMap fun c => L.map fun d =>
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2).filter (· == n)).length

/-- **D-B.32** (l. 2003) „punkty kraty 4D na sferze N: 24, 32, 48, 64 dla N = 2, 3, 5, 7; 112 dla
13”, zgodnie z regułą `8(N + 1)` dla nieparzystych pierwszych. -/
theorem DB_32 : r4 2 = 24 ∧ r4 3 = 32 ∧ r4 5 = 48 ∧ r4 7 = 64 ∧ r4 13 = 112 ∧
    8 * (3 + 1) = 32 ∧ 8 * (13 + 1) = 112 ∧
    ∀ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 15 → -3 ≤ a ∧ a ≤ 3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by norm_num, by norm_num, fun a b c d h => ?_⟩
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- **D-B.39** (l. 2013) „1859 + 167 = 2026”. -/
theorem DB_39 : 1859 + 167 = 2026 := by norm_num

/-! ## Dodatek C. Most Connesa–Meyera — krok 5 (l. 2082) -/

/-- **D-C.1** (l. 2070) „ściśnięcie dwa razy, a potem trzy razy, to ściśnięcie sześć razy”. -/
theorem DC_1 (f : ℝ → ℝ) (x : ℝ) : f (2 * (3 * x)) = f (6 * x) := by
  rw [← mul_assoc]; norm_num

/-- **D-C.5a** (l. 2082) „drganie własne przy zmianie skali o czynnik e^τ rośnie albo maleje jak
e^((Re s − ½)τ), a zachowana długość pozwala tylko na Re s = ½”. -/
theorem DC_5a (σ τ : ℝ) (hτ : τ ≠ 0) (h : Real.exp ((σ - 1 / 2) * τ) = 1) : σ = 1 / 2 := by
  rw [Real.exp_eq_one_iff] at h
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · exact absurd h hτ

/-- **D-C.5b** (l. 2082) „Odpowiednia całka zbiega się przy zerze tylko wtedy, gdy część
rzeczywista jest większa od ½, a przy nieskończoności tylko wtedy, gdy jest mniejsza od ½.
Żadne s nie spełnia obu warunków naraz.”

MODEL: drganie `x ↦ x^{s−1}`, kwadrat modułu `x^{2σ−2}` (σ = Re s). Mathlib:
`intervalIntegral.integrableOn_Ioo_rpow_iff`, `integrableOn_Ioi_rpow_iff`. -/
theorem DC_5b (σ : ℝ) :
    (MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (2 * σ - 2)) (Set.Ioo 0 1) ↔ 1 / 2 < σ) ∧
    (MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (2 * σ - 2)) (Set.Ioi 1) ↔ σ < 1 / 2) ∧
    ¬ (1 / 2 < σ ∧ σ < 1 / 2) := by
  refine ⟨?_, ?_, fun h => by linarith [h.1, h.2]⟩
  · rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)]; constructor <;> intro h <;> linarith
  · rw [integrableOn_Ioi_rpow_iff (by norm_num)]; constructor <;> intro h <;> linarith

end LekcjaModulo.EpilogDodatki

open LekcjaModulo.EpilogDodatki in
section
#print axioms E_1
#print axioms E_2
#print axioms E_5
#print axioms E_7_1
#print axioms E_8
#print axioms E_9
#print axioms A_1
#print axioms A_3
#print axioms A_6
#print axioms A_7
#print axioms A_10
#print axioms A_13
#print axioms A_15
#print axioms DB_1
#print axioms DB_2
#print axioms DB_3
#print axioms DB_4
#print axioms DB_6
#print axioms DB_8
#print axioms DB_9
#print axioms DB_10
#print axioms DB_11
#print axioms DB_12
#print axioms DB_13
#print axioms DB_14
#print axioms DB_16
#print axioms DB_18
#print axioms DB_19
#print axioms DB_20
#print axioms DB_21
#print axioms DB_22
#print axioms DB_23
#print axioms DB_24
#print axioms DB_30
#print axioms DB_31
#print axioms DB_32
#print axioms DB_39
#print axioms DC_1
#print axioms DC_5a
#print axioms DC_5b
end
