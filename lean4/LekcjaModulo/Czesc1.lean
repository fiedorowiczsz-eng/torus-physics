/-
# „Lekcja modulo” — formalizacja przejść: Prolog i Część I („Wskazówki, które wracają”)

Numery linii według `szkic.md` z 21 listopada 2026 (po dopisaniu ramki w prologu, linie 59–68).
Nazwa twierdzenia = ID przejścia z mapy `lean-przejscia/czesc-1-2.md`.
Zasady: bez `sorry`/`admit`/własnych aksjomatów; na końcu `#print axioms`.
Rachunki liczbowe idą przez `decide` / `decide +kernel` (jądro Lean, bez `native_decide`).
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace LekcjaModulo.Czesc1

open Complex
open scoped TensorProduct

/-! ## Narzędzia wspólne -/

instance fact_zero_lt_one_real : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- Obwód = 1 obrót. Okrąg jako `ℝ/ℤ`: położenie wskazówki to ułamek obrotu. -/
abbrev Okrag := AddCircle (1 : ℝ)

/-- Rozstrzygalna (dla jądra) wersja pierwszości: dzielniki próbne. -/
def primeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun m => decide (m < 2) || n % m != 0)

theorem primeB_iff (n : ℕ) : primeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt']
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmn => ?_⟩
    rcases h m hmn with h' | h'
    · simp at h'; omega
    · exact h'
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hmn => ?_⟩
    by_cases hm : m < 2
    · left; simpa using hm
    · right; exact h m (by omega) hmn

/-- Ile punktów `s ∈ [0,1)` spełnia `k·s ∈ ℤ` — dokładnie `k` (punkty `j/k`). -/
theorem count_hits (k : ℕ) (hk : 0 < k) :
    Set.ncard {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ m : ℤ, (k : ℝ) * s = m} = k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hset : {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ m : ℤ, (k : ℝ) * s = m} =
      (fun j : ℕ => (j : ℝ) / k) '' ↑(Finset.range k) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨h0, h1, m, hm⟩
      have hm0 : (0 : ℝ) ≤ m := by rw [← hm]; positivity
      have hm1 : (m : ℝ) < k := by rw [← hm]; nlinarith
      have hm0' : 0 ≤ m := by exact_mod_cast hm0
      have hm1' : m < k := by exact_mod_cast hm1
      refine ⟨m.toNat, by omega, ?_⟩
      have : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
        have := Int.toNat_of_nonneg hm0'
        exact_mod_cast this
      rw [this, ← hm]; field_simp
    · rintro ⟨j, hj, rfl⟩
      have hj' : (j : ℝ) < k := by exact_mod_cast hj
      refine ⟨by positivity, by rw [div_lt_one hk']; exact hj', j, ?_⟩
      push_cast; field_simp
  rw [hset, Set.ncard_image_of_injective, Set.ncard_coe_finset, Finset.card_range]
  intro a b h
  simp only at h
  have := (div_left_inj₀ hk'.ne').mp h
  exact_mod_cast this

/-! ## Prolog -/

/-- **P-2** (l. 24) „Jeśli jest dziesiąta i miną cztery godziny, zegar nie pokaże czternastej,
tylko drugą.”  MODEL: godziny w `ZMod 12`. -/
theorem P_2 : (10 + 4 : ZMod 12) = 2 := by decide

/-- **P-R1** (l. 59–62) Ramka: „Wszystko, co wraca, da się zapisać jak dzielenie z resztą:
x = n · T + r”.  Dla dowolnej wielkości rzeczywistej `x` i okresu `T > 0` istnieje
dokładnie jedno całkowite `n` z resztą `r = x − n·T ∈ [0, T)`. -/
theorem P_R1 (x T : ℝ) (hT : 0 < T) : ∃! n : ℤ, 0 ≤ x - n * T ∧ x - n * T < T := by
  refine ⟨⌊x / T⌋, ⟨?_, ?_⟩, ?_⟩
  · have := Int.floor_le (x / T); rw [le_div_iff₀ hT] at this; linarith
  · have := Int.lt_floor_add_one (x / T)
    rw [div_lt_iff₀ hT, add_mul, one_mul] at this; linarith
  · rintro n ⟨h1, h2⟩
    rw [eq_comm, Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hT]; linarith
    · rw [div_lt_iff₀ hT, add_mul, one_mul]; linarith

/-- **P-R1'** (l. 59–62) Wersja dla liczb naturalnych (`Nat.div_add_mod`): rozkład istnieje
i jest jednoznaczny. -/
theorem P_R1' (x T : ℕ) (hT : 0 < T) :
    x = x / T * T + x % T ∧ x % T < T ∧
    ∀ n r, x = n * T + r → r < T → n = x / T ∧ r = x % T := by
  refine ⟨by rw [Nat.div_add_mod'], Nat.mod_lt _ hT, fun n r hx hr => ?_⟩
  subst hx
  constructor
  · rw [show n * T + r = r + T * n by ring, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hr,
      zero_add]
  · rw [show n * T + r = r + T * n by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- **P-R2** (l. 64) „14 = 1 · 12 + 2. Wskazówka stoi na dwójce (r = 2), obeszła tarczę raz
(n = 1)”. -/
theorem P_R2 : (14 : ℕ) = 1 * 12 + 2 ∧ 14 / 12 = 1 ∧ 14 % 12 = 2 := by decide

/-- **P-R3** (l. 66) „o drugiej w nocy i o drugiej po południu wskazówka stoi tak samo”:
`2 ≡ 14 (mod 12)`, choć liczniki obiegów różnią się (0 i 1). -/
theorem P_R3 : (2 : ZMod 12) = 14 ∧ 2 / 12 ≠ 14 / 12 := by decide

/-- **P-R5** (l. 68) „Kiedy mierzę wszystko w obiegach … T znika z rachunku. Zostają …
ile pełnych obiegów i jaki ułamek obiegu”: `x / T = n + r / T`, a `r / T ∈ [0, 1)`. -/
theorem P_R5 (x T r : ℝ) (n : ℤ) (hT : 0 < T) (hx : x = n * T + r) (hr0 : 0 ≤ r)
    (hr : r < T) : x / T = n + r / T ∧ 0 ≤ r / T ∧ r / T < 1 := by
  refine ⟨?_, by positivity, by rw [div_lt_one hT]; exact hr⟩
  rw [hx]; field_simp

/-! ## Rozdział 1. Dwie wskazówki na obwarzanku -/

/-- **I-01.1** (l. 86) „Spotykają się o pierwszej, pięć minut i niecałe dwadzieścia osiem
sekund.”  MODEL: czas `t` w godzinach, godzinowa w położeniu `t/12` obrotu, minutowa `t`
obrotów; spotkanie = różnica położeń jest całkowita. Pierwsze spotkanie po północy to
`t = 12/11 h`, czyli 1 h 5 min i 27,27… s. -/
theorem I_01_1 :
    (∃ k : ℤ, (12 / 11 : ℝ) - (12 / 11) / 12 = k) ∧
    (∀ t : ℝ, 0 < t → (∃ k : ℤ, t - t / 12 = k) → 12 / 11 ≤ t) ∧
    (27 : ℝ) < 12 / 11 * 3600 - 3600 - 5 * 60 ∧ (12 / 11 * 3600 - 3600 - 5 * 60 : ℝ) < 28 := by
  refine ⟨⟨1, by norm_num⟩, ?_, by norm_num, by norm_num⟩
  rintro t ht ⟨k, hk⟩
  have h0 : (0 : ℝ) < k := by rw [← hk]; linarith
  have h1 : (1 : ℤ) ≤ k := by exact_mod_cast h0
  have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
  linarith

/-- **I-01.2** (l. 88–90, także I-01.4: l. 104 i podpis rys. 1.1) „Ile razy wskazówki spotykają się
w ciągu dwunastu godzin? … Jedenaście.” „Minutowa wyprzedza godzinową o jedenaście pełnych
okrążeń.”  MODEL jak w I-01.1; liczymy chwile `t ∈ [0, 12)`. To samo zbiór przecięć linii
ruchu `(θ, 12θ)` z przekątną „wskazówki razem” na torusie. -/
theorem I_01_2 :
    Set.ncard {t : ℝ | 0 ≤ t ∧ t < 12 ∧ ∃ k : ℤ, t - t / 12 = k} = 11 := by
  have hset : {t : ℝ | 0 ≤ t ∧ t < 12 ∧ ∃ k : ℤ, t - t / 12 = k} =
      (fun s : ℝ => 12 * s) '' {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ m : ℤ, ((11 : ℕ) : ℝ) * s = m} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h0, h1, k, hk⟩
      refine ⟨t / 12, ⟨by positivity, by linarith, k, ?_⟩, by ring⟩
      push_cast; linarith
    · rintro ⟨s, ⟨h0, h1, m, hm⟩, rfl⟩
      refine ⟨by positivity, by linarith, m, ?_⟩
      push_cast at hm; linarith
  rw [hset, Set.ncard_image_of_injective _ (fun a b h => by simpa using h)]
  exact count_hits 11 (by norm_num)

/-- **I-01.5** (l. 110–112) „Jest dwunasta. Mija siedemnaście godzin. … Piąta.”
„17 ≡ 5 (mod 12)”; „Siedemnaście godzin to jeden pełny obrót tarczy i jeszcze pięć godzin.” -/
theorem I_01_5 : (17 : ZMod 12) = 5 ∧ (17 : ℕ) = 1 * 12 + 5 := by decide

/-- **I-01.6** (l. 118) „Owiń n razy, dostaniesz zegar o n stanach. Dodawanie godzin to po prostu
obracanie tej tarczy.”  MODEL: nawinięcie stopnia `n` to `z ↦ zⁿ` na okręgu jednostkowym w ℂ;
punkty, które lądują w starcie, to pierwiastki z jedności. Jest ich dokładnie `n`
(`Complex.card_rootsOfUnity`), leżą równo, `exp(2πik/n)` (`Complex.mem_rootsOfUnity`), i tworzą
grupę izomorficzną z zegarem `ZMod n` (mnożenie punktów = dodawanie godzin; `zmodCyclicMulEquiv`). -/
theorem I_01_6 (n : ℕ) [NeZero n] :
    Nat.card (rootsOfUnity n ℂ) = n ∧
    (∀ x : ℂˣ, x ∈ rootsOfUnity n ℂ ↔ ∃ i < n, exp (2 * (Real.pi : ℂ) * I * (i / n)) = x) ∧
    Nonempty (rootsOfUnity n ℂ ≃* Multiplicative (ZMod n)) := by
  refine ⟨Complex.card_rootsOfUnity n, fun x => Complex.mem_rootsOfUnity n x, ?_⟩
  have h := zmodCyclicMulEquiv (rootsOfUnity.isCyclic (R := ℂ) (k := n))
  rw [Complex.card_rootsOfUnity] at h
  exact ⟨h.symm⟩

/-- **I-01.8** (l. 130) Skok co piątą część obrotu: „Po pięciu skokach stoi znowu na górze.”
Skok co trzecią, pięć skoków: „zostawiają ją na dwóch trzecich tarczy”.  MODEL: okrąg `ℝ/ℤ`. -/
theorem I_01_8 :
    (5 : ℕ) • (((1 : ℝ) / 5 : ℝ) : Okrag) = 0 ∧
    (5 : ℕ) • (((1 : ℝ) / 3 : ℝ) : Okrag) = (((2 : ℝ) / 3 : ℝ) : Okrag) ∧
    (((2 : ℝ) / 3 : ℝ) : Okrag) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← AddCircle.coe_nsmul]; norm_num
  · rw [← AddCircle.coe_nsmul, show (5 : ℕ) • ((1 : ℝ) / 3) = 2 / 3 + 1 by norm_num,
      AddCircle.coe_add_period]
  · rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    have : (3 : ℝ) * n = 2 := by rw [hn]; norm_num
    have : (3 : ℤ) * n = 2 := by exact_mod_cast this
    omega

/-- **I-01.9** (l. 132; też Rys. 1.3 i Rachunek I) „Wskazówka, która skacze o jedną d-tą obrotu,
wraca na start po n skokach wtedy i tylko wtedy, gdy d dzieli n.”  MODEL: `n • (1/d)` w `ℝ/ℤ`;
rząd elementu `1/d` to `d` (`AddCircle.addOrderOf_period_div`). -/
theorem I_01_9 (d n : ℕ) (hd : 0 < d) :
    n • (((1 : ℝ) / d : ℝ) : Okrag) = 0 ↔ d ∣ n := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, AddCircle.addOrderOf_period_div hd]

/-- **I-01.10** (l. 132) „szczelinę, która zostaje, gdy powrotu nie ma, da się zmierzyć”:
po `n` skokach o `1/d` wskazówka stoi na `(n mod d)/d` obrotu. -/
theorem I_01_10 (d n : ℕ) (hd : 0 < d) :
    n • (((1 : ℝ) / d : ℝ) : Okrag) = ((((n % d : ℕ) : ℝ) / d : ℝ) : Okrag) := by
  have hdd : d • (((1 : ℝ) / d : ℝ) : Okrag) = 0 := (I_01_9 d d hd).mpr dvd_rfl
  conv_lhs => rw [← Nat.mod_add_div n d]
  rw [add_nsmul, mul_nsmul, hdd, nsmul_zero, add_zero, ← AddCircle.coe_nsmul,
    nsmul_eq_mul]
  congr 1
  ring

/-- **I-01.12** (l. 144–148, Rys. 1.4) Bohater: „θt − 3θs = 0 (z dokładnością do pełnych obrotów)
… Linia ruchu owija się trzy razy wokół rurki i wraca do startu.” oraz (l. 156) „Rachunki …
działają tak samo z dwójką, piątką czy siódemką w miejscu trójki.”
MODEL: torus `ℝ/ℤ × ℝ/ℤ`, ruch `t ↦ (t, k·t)`, dowolna przekładnia `k`. Linia spełnia blokadę
`θt = k·θs`, wraca do startu przy `t = 1`, a dla `t ∈ (0,1)` jeszcze nie; kąt czasowy przechodzi
przez start dokładnie `k` razy na jeden obieg dziury (dla `k ≥ 1`). -/
theorem I_01_12 (k : ℕ) (hk : 0 < k) :
    (∀ t : ℝ, (((k : ℝ) * t : ℝ) : Okrag) = k • ((t : ℝ) : Okrag)) ∧
    ((((1 : ℝ) : Okrag), (((k : ℝ) * 1 : ℝ) : Okrag)) = (0, 0)) ∧
    (∀ t : ℝ, 0 < t → t < 1 → ((t : Okrag), (((k : ℝ) * t : ℝ) : Okrag)) ≠ (0, 0)) ∧
    Set.ncard {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ m : ℤ, (k : ℝ) * s = m} = k := by
  refine ⟨fun t => by rw [← AddCircle.coe_nsmul, nsmul_eq_mul], ?_, ?_, count_hits k hk⟩
  · rw [mul_one]
    have h1 : (((1 : ℝ) : ℝ) : Okrag) = 0 := AddCircle.coe_period 1
    have hk1 : (((k : ℝ) : ℝ) : Okrag) = 0 := by
      rw [← nsmul_one, AddCircle.coe_nsmul, h1, nsmul_zero]
    rw [h1, hk1]
  · intro t h0 h1 h
    have h' : ((t : ℝ) : Okrag) = 0 := congrArg Prod.fst h
    rw [AddCircle.coe_eq_zero_iff] at h'
    obtain ⟨n, hn⟩ := h'
    simp only [zsmul_eq_mul, mul_one] at hn
    have a : (0 : ℝ) < n := by rw [hn]; exact h0
    have b : (n : ℝ) < 1 := by rw [hn]; exact h1
    have a' : (0 : ℤ) < n := by exact_mod_cast a
    have b' : n < (1 : ℤ) := by exact_mod_cast b
    omega

/-! ## Rozdział 2. Sito, czyli zszywanie przerw -/

/-- **I-02.1** (l. 180) „Piętnaście to trzy razy pięć, a siedemnastki nie da się zapisać jako
iloczynu mniejszych liczb.” -/
theorem I_02_1 : (15 : ℕ) = 3 * 5 ∧ ¬ (15 : ℕ).Prime ∧ (17 : ℕ).Prime := by
  refine ⟨rfl, by norm_num, by norm_num⟩

/-- **I-02.3** (l. 188) Sito Eratostenesa: „To, co przecieka przez sito, to liczby pierwsze.”
Liczba `n ≥ 2` nie zostaje skreślona (żadna mniejsza pierwsza jej nie dzieli) dokładnie wtedy,
gdy jest pierwsza. -/
theorem I_02_3 (n : ℕ) (hn : 2 ≤ n) :
    (∀ p, p.Prime → p < n → ¬ p ∣ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hp
    have hlt := (Nat.not_prime_iff_minFac_lt hn).mp hp
    exact h _ (Nat.minFac_prime (by omega)) hlt (Nat.minFac_dvd n)
  · intro hp p pp hpn hdvd
    rcases hp.eq_one_or_self_of_dvd p hdvd with h | h
    · exact pp.one_lt.ne' h
    · omega

/-- Liczby z przedziału, które przetrwały skreślanie wielokrotności liczb dzielących `N`. -/
def ocalale (a len N : ℕ) : List ℕ := (List.range' a len).filter (fun n => Nat.gcd n N = 1)

/-- Lista odstępów między kolejnymi elementami. -/
def odstepy : List ℕ → List ℕ
  | a :: b :: t => (b - a) :: odstepy (b :: t)
  | _ => []

/-- **I-02.4** (l. 196) „po skreśleniu wielokrotności dwójki i trójki. Zostają tam liczby 23, 25, 29
i 31. Odstępy … 2, 4 i 2. … 25 wypada … Od 23 do 29 jest teraz 6.” -/
theorem I_02_4 : ocalale 23 9 6 = [23, 25, 29, 31] ∧ odstepy [23, 25, 29, 31] = [2, 4, 2] ∧
    5 ∣ 25 ∧ ocalale 23 9 30 = [23, 29, 31] ∧ odstepy [23, 29, 31] = [6, 2] := by decide

/-- **I-02.5** (l. 198–200) „przerwa a i przerwa b → przerwa a + b”: gdy znika punkt `y`
między `x` a `z`, odstępy się sumują. -/
theorem I_02_5 (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) : (y - x) + (z - y) = z - x := by omega

/-- **I-02.7** (l. 206, Rys. 2.1–2.2) „Trzy rytmy … razem powtarzają się co 30 kroków. W każdych
trzydziestu liczbach ocaleje osiem: 1, 7, 11, 13, 17, 19, 23 i 29. Odstępy … 6, 4, 2, 4, 2, 4,
6, 2. Potem wzór się powtarza”. -/
theorem I_02_7 :
    Nat.lcm (Nat.lcm 2 3) 5 = 30 ∧
    ocalale 0 30 30 = [1, 7, 11, 13, 17, 19, 23, 29] ∧
    odstepy ([1, 7, 11, 13, 17, 19, 23, 29] ++ [31]) = [6, 4, 2, 4, 2, 4, 6, 2] ∧
    (∀ n : ℕ, Nat.Coprime (n + 30) 30 ↔ Nat.Coprime n 30) := by
  refine ⟨by decide, by decide, by decide, fun n => ?_⟩
  exact Nat.coprime_add_self_left

/-- **I-02.8** (l. 212) „Pierwszy odstęp za jedynką wynosi 6, więc następna pierwsza to 1 + 6 = 7.
Gdyby siódemka była złożona, jej mniejszy dzielnik też przetrwałby …”  Ogólnie: pierwszy
ocalały punkt koła większy od 1 jest liczbą pierwszą. -/
theorem I_02_8 (N m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m N)
    (hfirst : ∀ k, k < m → 1 < k → ¬ Nat.Coprime k N) : m.Prime := by
  by_contra hp
  have hlt := (Nat.not_prime_iff_minFac_lt (by omega)).mp hp
  have h1 : 1 < m.minFac := (Nat.minFac_prime (by omega)).one_lt
  exact hfirst _ hlt h1 (Nat.Coprime.coprime_dvd_left (Nat.minFac_dvd m) hc)

/-- **I-02.8'** konkretnie dla koła 30: `7 = 1 + 6` jest pierwszym ocalałym po 1, więc pierwsza. -/
theorem I_02_8' : (7 : ℕ) = 1 + 6 ∧ (7 : ℕ).Prime :=
  ⟨rfl, I_02_8 30 7 (by norm_num) (by decide) (by decide)⟩

set_option maxRecDepth 100000 in
/-- **I-02.9** (l. 212; Rachunek I l. 407) „powtarza się koło siedem razy, do 210 kroków … Zostaje
48 kandydatów, a odstępy między nimi to 15 dwójek, 15 czwórek, 14 szóstek, 2 ósemki i 2
dziesiątki.” -/
theorem I_02_9 :
    (ocalale 0 210 210).length = 48 ∧
    (odstepy (ocalale 0 210 210 ++ [211])).count 2 = 15 ∧
    (odstepy (ocalale 0 210 210 ++ [211])).count 4 = 15 ∧
    (odstepy (ocalale 0 210 210 ++ [211])).count 6 = 14 ∧
    (odstepy (ocalale 0 210 210 ++ [211])).count 8 = 2 ∧
    (odstepy (ocalale 0 210 210 ++ [211])).count 10 = 2 ∧
    (odstepy (ocalale 0 210 210 ++ [211])).length = 48 := by
  decide +kernel

/-- **I-02.12** (l. 218) „Jedynka ocalała, a nie jest pierwsza. Liczba 49 też przechodzi przez sito
dwójki, trójki i piątki, a przecież 49 to siedem razy siedem.” -/
theorem I_02_12 : Nat.Coprime 1 30 ∧ ¬ (1 : ℕ).Prime ∧ Nat.Coprime 49 30 ∧ (49 : ℕ) = 7 * 7 := by
  refine ⟨by decide, Nat.not_prime_one, by decide, rfl⟩

/-- **I-02.14** (l. 220) Okno pewności: „jeśli następna pierwsza to q, to w oknie od q do q²
ocalałe są pewne.”  Liczba `2 ≤ n < q²`, której nie dzieli żadna pierwsza mniejsza od `q`,
jest pierwsza. (Wnioskowanie z tekstu: złożona `n` ma dzielnik `≤ √n`.) -/
theorem I_02_14 (q n : ℕ) (hn2 : 2 ≤ n) (hnq : n < q ^ 2)
    (hs : ∀ p, p.Prime → p < q → ¬ p ∣ n) : n.Prime := by
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hlt : n.minFac < q := by
    by_contra h
    push Not at h
    have : q ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h 2
    omega
  exact hs _ (Nat.minFac_prime (by omega)) hlt (Nat.minFac_dvd n)

/-- **I-02.13** (l. 220) „Po skreśleniu wielokrotności 2, 3 i 5 każdy ocalały punkt od 7 do 48
jest liczbą pierwszą.” (rachunek) -/
theorem I_02_13 : (ocalale 7 42 30).all primeB = true := by decide +kernel

/-- **I-02.15** (l. 220) „Na samym q² czeka pierwszy intruz.”  `q²` przechodzi przez sito
pierwszych `< q`, a nie jest pierwsza; z I-02.14 jest to pierwsza złożona ocalała. -/
theorem I_02_15 (q : ℕ) (hq : q.Prime) :
    (∀ p, p.Prime → p < q → ¬ p ∣ q ^ 2) ∧ ¬ (q ^ 2).Prime := by
  refine ⟨fun p hp hpq hdvd => ?_, ?_⟩
  · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd)
    omega
  · exact Nat.Prime.not_prime_pow' (by norm_num)

/-- Pary bliźniaków `(p, p+2)` z obiema liczbami w `[a, b]`. -/
def blizniaki (a b : ℕ) : List ℕ :=
  (List.range' a (b + 1 - a)).filter (fun p => primeB p && primeB (p + 2) && decide (p + 2 ≤ b))

/-- **I-02.16** (l. 226) „W oknie od 7 do 48 są cztery pary … 11 i 13, 17 i 19, 29 i 31, 41 i 43.
… W następnym oknie, od 11 do 120, jest ich osiem.” -/
theorem I_02_16 : blizniaki 7 48 = [11, 17, 29, 41] ∧
    blizniaki 11 120 = [11, 17, 29, 41, 59, 71, 101, 107] := by decide +kernel

/-- **I-02.17** (l. 226) „Czy w każdym kolejnym oknie znajdzie się choć jedna para? Gdyby tak było,
bliźniaków byłoby nieskończenie wiele.” -/
theorem I_02_17
    (h : ∀ q : ℕ, q.Prime → ∃ p, q ≤ p ∧ p + 2 < q ^ 2 ∧ p.Prime ∧ (p + 2).Prime) :
    Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (a + 1)
  obtain ⟨p, hp1, -, hp3, hp4⟩ := h q hq2
  exact ⟨p, ⟨hp3, hp4⟩, by omega⟩

/-! ## Rozdział 3. Szóstka też się domyka -/

/-- **I-03.1** (l. 254–256; także I-03.3: l. 260) „Szczelina dla pięciu skoków co piątą część obrotu wynosi zero. Dla sześciu
skoków co szóstą część też zero. … Sześć skoków wraca … co pół obrotu albo co trzecią …
Pięć skoków wraca tylko przy skoku co piątą część obrotu.”
(Uwaga: trywialnie wraca też skok o cały obrót, `d = 1`.) -/
theorem I_03_1 :
    (5 : ℕ) • (((1 : ℝ) / (5 : ℕ) : ℝ) : Okrag) = 0 ∧
    (6 : ℕ) • (((1 : ℝ) / (6 : ℕ) : ℝ) : Okrag) = 0 ∧
    (6 : ℕ) • (((1 : ℝ) / (2 : ℕ) : ℝ) : Okrag) = 0 ∧
    (6 : ℕ) • (((1 : ℝ) / (3 : ℕ) : ℝ) : Okrag) = 0 ∧
    ∀ d : ℕ, 1 < d → ((5 : ℕ) • (((1 : ℝ) / d : ℝ) : Okrag) = 0 ↔ d = 5) := by
  refine ⟨(I_01_9 5 5 (by norm_num)).mpr dvd_rfl, (I_01_9 6 6 (by norm_num)).mpr dvd_rfl,
    (I_01_9 2 6 (by norm_num)).mpr (by norm_num), (I_01_9 3 6 (by norm_num)).mpr (by norm_num),
    fun d hd => ?_⟩
  rw [I_01_9 d 5 (by omega)]
  constructor
  · intro h
    rcases (Nat.prime_five.eq_one_or_self_of_dvd d h) with h' | h' <;> omega
  · rintro rfl; exact dvd_rfl

/-- Nawinięcie okręgu stopnia `n`: `x ↦ n·x` na `ℝ/ℤ` (MODEL). -/
def nawin (n : ℕ) : Okrag → Okrag := fun x => n • x

/-- **I-03.4** (l. 264; też l. 274 i Rachunek I) „Najpierw owijasz dwa razy, a potem … trzy razy.
Albo odwrotnie … Wynik jest ten sam. Nawinięcia się składają, a ich krotności mnożą”. -/
theorem I_03_4 (a b : ℕ) : nawin a ∘ nawin b = nawin (a * b) ∧
    nawin 3 ∘ nawin 2 = nawin 6 ∧ nawin 2 ∘ nawin 3 = nawin 6 := by
  have key : ∀ a b : ℕ, nawin a ∘ nawin b = nawin (a * b) := fun a b => by
    funext x; simp [nawin, Function.comp, mul_nsmul', mul_comm]
  exact ⟨key a b, key 3 2, key 2 3⟩

/-- Nawinięcia różnych stopni są różnymi odwzorowaniami (stopień da się odczytać z mapy). -/
theorem nawin_inj {m k : ℕ} (h : nawin m = nawin k) : m = k := by
  set N := m + k + 1 with hN
  have hord : addOrderOf (((1 : ℝ) / N : ℝ) : Okrag) = N :=
    AddCircle.addOrderOf_period_div (by omega)
  have hx := congrFun h (((1 : ℝ) / N : ℝ) : Okrag)
  simp only [nawin] at hx
  have key : ∀ i j : ℕ, i ≤ j → j < N →
      i • (((1 : ℝ) / N : ℝ) : Okrag) = j • (((1 : ℝ) / N : ℝ) : Okrag) → i = j := by
    intro i j hij hj hh
    have e : (j - i) • (((1 : ℝ) / N : ℝ) : Okrag) = 0 := by
      have e1 : j • (((1 : ℝ) / N : ℝ) : Okrag) =
          i • (((1 : ℝ) / N : ℝ) : Okrag) + (j - i) • (((1 : ℝ) / N : ℝ) : Okrag) := by
        rw [← add_nsmul, Nat.add_sub_cancel' hij]
      rw [e1] at hh
      simpa using hh.symm
    by_cases h0 : j - i = 0
    · omega
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hord] at e
    have := Nat.le_of_dvd (by omega) e
    omega
  rcases le_total m k with hmk | hmk
  · exact key m k hmk (by omega) hx
  · exact (key k m hmk (by omega) hx.symm).symm

/-- Nawinięcie stopnia `n` „da się zrobić na raty”: jest złożeniem dwóch nawinięć stopni `≥ 2`. -/
def rozkladalne (n : ℕ) : Prop := ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ nawin n = nawin a ∘ nawin b

/-- **I-03.6** (l. 272; Rachunek I) „nawinięcie okręgu stopnia p jest nierozkładalne dokładnie
wtedy, gdy p jest liczbą pierwszą.”  MODEL: nawinięcia `x ↦ n·x` na `ℝ/ℤ`, składanie map.
(Wierność: rozkład wśród dowolnych nakryć okręgu dałby to samo, bo nakrycia okręgu to dokładnie
te mapy z dokładnością do obrotu — tego ogólnego faktu tu nie formalizujemy.) -/
theorem I_03_6 (n : ℕ) (hn : 2 ≤ n) : ¬ rozkladalne n ↔ n.Prime := by
  have hr : rozkladalne n ↔ ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b := by
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      rw [(I_03_4 a b).1] at h
      exact ⟨a, b, ha, hb, nawin_inj h⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨a, b, ha, hb, ((I_03_4 a b).1).symm⟩
  rw [hr]
  constructor
  · intro h
    by_contra hp
    obtain ⟨m, ⟨c, rfl⟩, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 hn hp
    refine h ⟨m, c, hm2, ?_, rfl⟩
    by_contra hc
    push Not at hc
    interval_cases c <;> omega
  · rintro hp ⟨a, b, ha, hb, rfl⟩
    rcases hp.eq_one_or_self_of_dvd a (dvd_mul_right a b) with h | h
    · omega
    · have : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
      omega

/-- **I-03.5** (l. 266) „Pięciokrotnego nawinięcia nie da się zrobić na raty. … pięć nie dzieli się
ani przez dwa, ani przez trzy, ani przez cztery.” -/
theorem I_03_5 : ¬ rozkladalne 5 ∧ ¬ (2 ∣ 5 ∨ 3 ∣ 5 ∨ 4 ∣ 5) :=
  ⟨(I_03_6 5 (by norm_num)).mpr Nat.prime_five, by decide⟩

/-- **I-03.7** (l. 274) „Wystarczyło składać nawinięcia, a mnożenie pojawiło się samo, razem
z pojęciem liczby nierozkładalnej.”  Złożenie nawinięć to nawinięcie o iloczynie stopni,
a stopień jest wyznaczony przez mapę — więc składanie map *jest* mnożeniem liczb. -/
theorem I_03_7 (a b c : ℕ) : nawin a ∘ nawin b = nawin c ↔ c = a * b := by
  rw [(I_03_4 a b).1]
  exact ⟨fun h => (nawin_inj h).symm, fun h => by rw [h]⟩

/-- Koszt obiegu (MODEL z ramki l. 280–286): kara za odejście od ulubionego stosunku `r`
liczona w kwadracie, `(m − r·n)²`, plus kara `λ·(n² + m²)` rosnąca z liczbą okrążeń. -/
def koszt (r lam : ℝ) (n m : ℤ) : ℝ := ((m : ℝ) - r * n) ^ 2 + lam * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)

/-- **I-03.8** (l. 284–286) „E(da, db) = d² · E(a, b)”; „Każda kara rośnie wtedy czterokrotnie …
Trzy powtórzenia kosztują dziewięć razy więcej.” -/
theorem I_03_8 (r lam : ℝ) (d n m : ℤ) :
    koszt r lam (d * n) (d * m) = (d : ℝ) ^ 2 * koszt r lam n m := by
  simp only [koszt]; push_cast; ring

/-- **I-03.9** (l. 286) „Dlatego liczby okrążeń najtańszego obiegu nigdy nie mają wspólnego
dzielnika większego niż jeden.”  Wersja ogólna: dowolny koszt jednorodny stopnia 2 (`E(dn,dm) =
d²E(n,m)`), dodatni na niezerowych obiegach — każdy obieg minimalny ma `nwd = 1`. -/
theorem I_03_9 (E : ℤ → ℤ → ℝ) (hom : ∀ d n m : ℤ, E (d * n) (d * m) = (d : ℝ) ^ 2 * E n m)
    (pos : ∀ n m : ℤ, (n, m) ≠ (0, 0) → 0 < E n m)
    (n m : ℤ) (hnm : (n, m) ≠ (0, 0))
    (hmin : ∀ n' m' : ℤ, (n', m') ≠ (0, 0) → E n m ≤ E n' m') : Int.gcd n m = 1 := by
  have hdn := Int.gcd_dvd_left (a := n) (b := m)
  have hdm := Int.gcd_dvd_right (a := n) (b := m)
  generalize hg : Int.gcd n m = g at hdn hdm ⊢
  obtain ⟨n', hn'⟩ := hdn
  obtain ⟨m', hm'⟩ := hdm
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Int.gcd_eq_zero_iff] at hg
    have h0 := hg
    exact hnm (by rw [h0.1, h0.2])
  have hne : (n', m') ≠ (0, 0) := by
    intro h
    simp only [Prod.mk.injEq] at h
    apply hnm
    rw [hn', hm', h.1, h.2]; simp
  have hE : E n m = (g : ℝ) ^ 2 * E n' m' := by
    rw [hn', hm']; exact_mod_cast hom g n' m'
  have hpos := pos n' m' hne
  have hle := hmin n' m' hne
  rw [hE] at hle
  have hg1 : (g : ℝ) ^ 2 ≤ 1 := by
    by_contra h; push Not at h
    nlinarith
  have hg1' : g ^ 2 ≤ 1 := by exact_mod_cast hg1
  have : g ≤ 1 := by nlinarith
  omega

/-- **I-03.9'** Model z książki (`λ > 0`) spełnia założenia I-03.9. -/
theorem I_03_9' (r lam : ℝ) (hl : 0 < lam) (n m : ℤ) (hnm : (n, m) ≠ (0, 0))
    (hmin : ∀ n' m' : ℤ, (n', m') ≠ (0, 0) → koszt r lam n m ≤ koszt r lam n' m') :
    Int.gcd n m = 1 := by
  refine I_03_9 (koszt r lam) (I_03_8 r lam) ?_ n m hnm hmin
  intro a b hab
  have : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 > 0 := by
    by_contra h; push Not at h
    have ha : (a : ℝ) = 0 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
    have hb : (b : ℝ) = 0 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
    exact hab (by simp only [Prod.mk.injEq]; exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩)
  simp only [koszt]; positivity

/-- **R-I.11** — KONTRPRZYKŁAD do zdania z Rachunku I (l. 417) „twierdzenie działa dla każdego
kosztu kwadratowego”: dla kosztu kwadratowego `(m − 2n)²` (bez kary za okrążenia) obieg
`(2, 4)` jest najtańszy (koszt 0), a `nwd(2,4) = 2`. Potrzebna jest dodatniość kosztu. -/
theorem R_I_11 :
    (∀ n' m' : ℤ, (n', m') ≠ (0, 0) → koszt 2 0 2 4 ≤ koszt 2 0 n' m') ∧ Int.gcd 2 4 = 2 := by
  refine ⟨fun n' m' _ => ?_, by decide⟩
  simp only [koszt]; push_cast; nlinarith [sq_nonneg ((m' : ℝ) - 2 * n')]

/-- **I-03.10** (l. 286) „Ułamki 1/2, 2/5 i 4/9 są nieskracalne, choć czwórka i dziewiątka nie są
pierwsze.” -/
theorem I_03_10 : Nat.gcd 1 2 = 1 ∧ Nat.gcd 2 5 = 1 ∧ Nat.gcd 4 9 = 1 ∧
    ¬ (4 : ℕ).Prime ∧ ¬ (9 : ℕ).Prime := by
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num⟩

/-- **I-03.13** (l. 298) „Sześć stanów rozkłada się na dwie niezależne części. Pięciu stanów tak się
nie da.”  MODEL: układ kwantowy o `n` stanach = przestrzeń ℂ wymiaru `n`; podział na dwie
niezależne części = iloczyn tensorowy `V ⊗ W` (`Module.finrank_tensorProduct`). -/
theorem I_03_13 :
    Module.finrank ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) = 6 ∧
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W],
      Module.finrank ℂ (V ⊗[ℂ] W) = 5 → Module.finrank ℂ V = 1 ∨ Module.finrank ℂ W = 1 := by
  refine ⟨by simp, fun V W _ _ _ _ h => ?_⟩
  rw [Module.finrank_tensorProduct] at h
  rcases Nat.prime_five.eq_one_or_self_of_dvd _ (Dvd.intro _ h) with h1 | h1
  · exact Or.inl h1
  · right; rw [h1] at h; omega

/-- **I-03.16** (l. 310) „Podaj obwarzankowi liczbę 91, a odpowie: rozkłada się, … 7 złożone
z … 13. Podaj mu 97 … nie rozkłada się. … 98? 99? 100? 101? Dopiero przy 101 …” -/
theorem I_03_16 : (91 : ℕ) = 7 * 13 ∧ rozkladalne 91 ∧ ¬ rozkladalne 97 ∧ (101 : ℕ).Prime ∧
    ∀ n : ℕ, 97 < n → n < 101 → ¬ n.Prime := by
  refine ⟨rfl, ?_, (I_03_6 97 (by norm_num)).mpr (by norm_num), by norm_num, ?_⟩
  · exact ⟨7, 13, by norm_num, by norm_num, ((I_03_4 7 13).1).symm⟩
  · intro n h1 h2
    interval_cases n <;> norm_num

/-! ## Rozdział 4. Ćwierćobrót, który zrodził i -/

/-- **I-04.1** (l. 322) „Minus to pół obrotu. … dlaczego minus razy minus daje plus. … Dwa półobroty
to pełny obrót.”  `−1 = e^{iπ}` (`Complex.exp_pi_mul_I`). -/
theorem I_04_1 : exp ((Real.pi : ℂ) * I) = -1 ∧ (-1 : ℂ) * (-1) = 1 ∧
    exp ((Real.pi : ℂ) * I) * exp ((Real.pi : ℂ) * I) = 1 := by
  refine ⟨Complex.exp_pi_mul_I, by norm_num, by rw [Complex.exp_pi_mul_I]; norm_num⟩

/-- **I-04.2** (l. 324, też l. 314) „Kwadrat liczby nigdy nie jest ujemny. … Jaki ruch, zrobiony dwa
razy, daje półobrót? Ćwierćobrót.”  Rzeczywisty kwadrat jest nieujemny; w ℂ rozwiązaniami
`z² = −1` są dokładnie `i` i `−i` (ćwierćobrót w lewo lub w prawo). -/
theorem I_04_2 : (∀ x : ℝ, 0 ≤ x ^ 2) ∧ ∀ z : ℂ, z ^ 2 = -1 ↔ z = I ∨ z = -I := by
  refine ⟨fun x => sq_nonneg x, fun z => ?_⟩
  rw [← Complex.I_sq, sq_eq_sq_iff_eq_or_eq_neg]

/-- **I-04.3** (l. 328–330) „i · i = −1”; „Cztery ćwierćobroty prowadzą od jedynki przez i, minus
jeden i minus i z powrotem do jedynki.”  Rząd `i` wynosi 4. -/
theorem I_04_3 : I * I = -1 ∧ I ^ 2 = -1 ∧ I ^ 3 = -I ∧ I ^ 4 = 1 ∧ orderOf I = 4 := by
  refine ⟨Complex.I_mul_I, Complex.I_sq, by rw [pow_succ, Complex.I_sq]; ring,
    Complex.I_pow_four, ?_⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := orderOf_eq_prime_pow (p := 2) (n := 1) (x := I)
    (by rw [pow_one, Complex.I_sq]; norm_num) (by norm_num [Complex.I_pow_four])
  simpa using h

/-- **I-04.5** (l. 338) Bombelli: „2 + i oraz 2 − i, podniesione do sześcianu dają akurat to, czego
wzór potrzebował. Po zsumowaniu części urojone się znosiły i wychodziło dokładnie cztery.”
`(2 ± i)³ = 2 ± 11i`, `(2+i) + (2−i) = 4`, a 4 jest pierwiastkiem `x³ = 15x + 4`. -/
theorem I_04_5 : (2 + I) ^ 3 = 2 + 11 * I ∧ (2 - I) ^ 3 = 2 - 11 * I ∧
    (2 + I) + (2 - I) = 4 ∧ (4 : ℝ) ^ 3 = 15 * 4 + 4 := by
  refine ⟨?_, ?_, by ring, by norm_num⟩
  · have : (2 + I) ^ 3 = 8 + 12 * I + 6 * I ^ 2 + I ^ 2 * I := by ring
    rw [this, Complex.I_sq]; ring
  · have : (2 - I) ^ 3 = 8 - 12 * I + 6 * I ^ 2 - I ^ 2 * I := by ring
    rw [this, Complex.I_sq]; ring

/-- **I-04.7** (l. 346) „Pięć to po prostu pięć plus zero razy i.”; „Równanie, którego
rozwiązaniami są 2 i 3, ma oba dodatnie.”; „Podnoszenie do kwadratu podwaja kąt wskazówki,
a wtedy dwie wskazówki ustawione naprzeciw siebie lądują w tym samym miejscu. Odwracając kwadrat,
nie wiemy, z której przyszliśmy.”; „… wokół środka 2,5 …: dwa i pół minus pół, dwa i pół plus pół.” -/
theorem I_04_7 :
    ((5 : ℂ) = 5 + 0 * I ∧ (5 : ℂ).im = 0) ∧
    (∀ x : ℝ, x ^ 2 - 5 * x + 6 = 0 ↔ x = 2 ∨ x = 3) ∧
    (∀ r θ : ℝ, ((r : ℂ) * exp (θ * I)) ^ 2 = (r : ℂ) ^ 2 * exp ((2 * θ : ℝ) * I)) ∧
    (∀ z : ℂ, (-z) ^ 2 = z ^ 2) ∧
    (∀ z w : ℂ, z ^ 2 = w ^ 2 ↔ z = w ∨ z = -w) ∧
    (∀ x : ℝ, x ^ 2 - 5 * x + 6 = (x - 5 / 2) ^ 2 - (1 / 2) ^ 2) ∧
    ((2 : ℝ) = 5 / 2 - 1 / 2 ∧ (3 : ℝ) = 5 / 2 + 1 / 2) := by
  refine ⟨⟨by simp, by simp⟩, fun x => ?_, fun r θ => ?_, fun z => neg_sq z,
    fun z w => sq_eq_sq_iff_eq_or_eq_neg, fun x => by ring, by norm_num, by norm_num⟩
  · constructor
    · intro h
      have : (x - 2) * (x - 3) = 0 := by linarith [h]
      rcases mul_eq_zero.mp this with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> norm_num
  · rw [mul_pow, ← Complex.exp_natCast_mul]; push_cast; ring_nf

/-- **I-04.8** (l. 360) „Mnożenie dwóch takich liczb to obrót o sumę ich kątów i rozciągnięcie
o iloczyn ich długości.”  (`Complex.norm_mul`, `Complex.arg_mul_coe_angle`) -/
theorem I_04_8 (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z * w‖ = ‖z‖ * ‖w‖ ∧ ((z * w).arg : Real.Angle) = z.arg + w.arg :=
  ⟨Complex.norm_mul z w, Complex.arg_mul_coe_angle hz hw⟩

/-- **I-04.16** (l. 362) „strzałkę 2 + i … jej długość to pierwiastek z pięciu. … Pomnóżmy je. …
Wychodzi strzałka leżąca na osi, o długości pięć.”  (Kąt „około 26,6 stopnia” — patrz mapa:
nie formalizowany.) -/
theorem I_04_16 : ‖(2 : ℂ) + I‖ = Real.sqrt 5 ∧ ‖(2 : ℂ) - I‖ = Real.sqrt 5 ∧
    ((2 : ℂ) + I) * (2 - I) = 5 ∧ Real.sqrt 5 * Real.sqrt 5 = 5 := by
  refine ⟨?_, ?_, ?_, Real.mul_self_sqrt (by norm_num)⟩
  · rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  · rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  · have : ((2 : ℂ) + I) * (2 - I) = 4 - I ^ 2 := by ring
    rw [this, Complex.I_sq]; norm_num

/-- **I-04.17** (l. 364; Rachunek I) „Pięć, liczba pierwsza w zwykłej arytmetyce, rozkłada się na dwa
czynniki”: w GaussianInt `5 = (2+i)(2−i)`, żaden czynnik nie jest odwracalny, więc 5 nie jest pierwsza
w GaussianInt (`GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`). -/
theorem I_04_17 :
    (⟨2, 1⟩ : GaussianInt) * ⟨2, -1⟩ = 5 ∧ ¬ IsUnit (⟨2, 1⟩ : GaussianInt) ∧ ¬ IsUnit (⟨2, -1⟩ : GaussianInt) ∧
    (5 : ℕ).Prime ∧ ¬ Prime ((5 : ℕ) : GaussianInt) := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨by decide, ?_, ?_, Nat.prime_five, ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff' (by norm_num)]; decide
  · rw [← Zsqrtd.norm_eq_one_iff' (by norm_num)]; decide
  · rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 5]; decide

/-- **I-04.18** (podpis Rys. 4.2, l. 366) „Bok 2 + i i jego ćwierćobrót rozpinają na kratce kwadrat
o polu 5”.  Pole równoległoboku rozpiętego przez `z` i `i·z` to `|z|²`. -/
theorem I_04_18 (z : ℂ) : z.re * (I * z).im - z.im * (I * z).re = Complex.normSq z ∧
    ((2 : ℂ) + I).re * (I * (2 + I)).im - ((2 : ℂ) + I).im * (I * (2 + I)).re = 5 := by
  refine ⟨by simp [Complex.normSq_apply], by simp; norm_num⟩

/-- Liczby `≤ 10` będące sumą dwóch kwadratów. -/
def sumyKwadratow : List ℕ :=
  (List.range 11).filter (fun n => (List.range 4).any (fun a => (List.range 4).any
    (fun b => a * a + b * b == n)))

/-- **I-04.19** (l. 370) „Trójka nie pęka. Żeby pękła, na kratce musiałby istnieć punkt odległy od
środka o pierwiastek z trzech. Sumy kwadratów … 0, 1, 2, 4, 5, 8, 9, 10…, a trójki wśród nich nie
ma. Z tego samego powodu nie pęka siódemka. Pękają za to 13, 17 i 29.”
Wniosek „musiałby istnieć punkt” sformalizowany przez normę: jeśli `3 = αβ` bez jedności, to
`N(α) = 3`. -/
theorem I_04_19 :
    sumyKwadratow = [0, 1, 2, 4, 5, 8, 9, 10] ∧
    (∀ α β : GaussianInt, α * β = 3 → ¬ IsUnit α → ¬ IsUnit β → α.re ^ 2 + α.im ^ 2 = 3) ∧
    Prime ((3 : ℕ) : GaussianInt) ∧ Prime ((7 : ℕ) : GaussianInt) ∧
    ((⟨3, 2⟩ : GaussianInt) * ⟨3, -2⟩ = 13 ∧ (⟨4, 1⟩ : GaussianInt) * ⟨4, -1⟩ = 17 ∧
      (⟨5, 2⟩ : GaussianInt) * ⟨5, -2⟩ = 29) ∧
    ¬ Prime ((13 : ℕ) : GaussianInt) ∧ ¬ Prime ((17 : ℕ) : GaussianInt) ∧ ¬ Prime ((29 : ℕ) : GaussianInt) := by
  refine ⟨by decide, ?_, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · intro α β h hα hβ
    have hn : α.norm * β.norm = 9 := by rw [← Zsqrtd.norm_mul, h]; decide
    have hα' : α.norm ≠ 1 := fun e => hα ((Zsqrtd.norm_eq_one_iff' (by norm_num) α).mp e)
    have hβ' : β.norm ≠ 1 := fun e => hβ ((Zsqrtd.norm_eq_one_iff' (by norm_num) β).mp e)
    have hα0 : 0 ≤ α.norm := Zsqrtd.norm_nonneg (by norm_num) α
    have hβ0 : 0 ≤ β.norm := Zsqrtd.norm_nonneg (by norm_num) β
    have hβ1 : 1 ≤ β.norm := by
      by_contra hb
      have hb0 : β.norm = 0 := by omega
      rw [hb0] at hn; simp at hn
    have hαn : α.norm = 3 := by
      have hle : α.norm ≤ 9 := by nlinarith
      interval_cases h1 : α.norm <;> omega
    rw [Zsqrtd.norm_def] at hαn
    nlinarith
  · haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3]
  · haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 7]
  · haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 13]; decide
  · haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 17]; decide
  · haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
    rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 29]; decide

/-- **I-04.20** (l. 370; Rachunek I) Reguła Fermata–Eulera: „Liczba pierwsza dająca resztę 1
z dzielenia przez 4 jest sumą dwóch kwadratów i na kratce Gaussa pęka. Liczba pierwsza dająca
resztę 3 zostaje pierwsza. Dwójka … pęka na 1 + i oraz 1 − i, a te dwa czynniki różnią się tylko
ćwierćobrotem.”  (`Nat.Prime.sq_add_sq`, `GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`) -/
theorem I_04_20 :
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ∧ ¬ Prime ((p : ℕ) : GaussianInt)) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 → Prime ((p : ℕ) : GaussianInt)) ∧
    ((⟨1, 1⟩ : GaussianInt) * ⟨1, -1⟩ = 2 ∧ (⟨1, -1⟩ : GaussianInt) = ⟨0, -1⟩ * ⟨1, 1⟩ ∧
      ¬ Prime ((2 : ℕ) : GaussianInt)) := by
  refine ⟨fun p hp h1 => ?_, fun p hp h3 => ?_, by decide, by decide, ?_⟩
  · haveI := Fact.mk hp
    refine ⟨Nat.Prime.sq_add_sq (by omega), ?_⟩
    rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p]; omega
  · haveI := Fact.mk hp
    rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p]; exact h3
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 2]; decide

/-- **I-04.22** (l. 372) „Na okręgu, gdzie wolno tylko owijać, pięć jest nierozkładalne. Na
płaszczyźnie z ćwierćobrotem pięć się rozkłada.” -/
theorem I_04_22 : ¬ rozkladalne 5 ∧ ¬ Prime ((5 : ℕ) : GaussianInt) :=
  ⟨I_03_5.1, I_04_17.2.2.2.2⟩

/-- Kratka Gaussa w płaszczyźnie zespolonej. -/
def kratka : Set ℂ := Set.range GaussianInt.toComplex

/-- **I-04.23** (l. 374) „Mnożenia, które przenoszą tę kratkę samą na siebie, to dokładnie liczby
całkowite Gaussa.”  Dwie lektury:
(a) mnożenie przenosi kratkę *w* nią samą (`αL ⊆ L`) ⇔ `α ∈ GaussianInt` — PRAWDA;
(b) mnożenie przenosi kratkę *na* nią samą (`αL = L`) ⇔ `α ∈ {1, −1, i, −i}` — wtedy zdanie
z książki jest FAŁSZYWE (np. `α = 2` przenosi kratkę w siebie, ale nie na siebie). -/
theorem I_04_23 (α : ℂ) :
    ((∀ w ∈ kratka, α * w ∈ kratka) ↔ α ∈ kratka) ∧
    (((∀ w ∈ kratka, α * w ∈ kratka) ∧ (∀ w ∈ kratka, ∃ v ∈ kratka, α * v = w)) ↔
      (α = 1 ∨ α = -1 ∨ α = I ∨ α = -I)) := by
  have into : (∀ w ∈ kratka, α * w ∈ kratka) ↔ α ∈ kratka := by
    constructor
    · intro h
      have := h 1 ⟨1, GaussianInt.toComplex_one⟩
      simpa using this
    · rintro ⟨a, rfl⟩ w ⟨b, rfl⟩
      exact ⟨a * b, GaussianInt.toComplex_mul a b⟩
  refine ⟨into, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := into.mp h1
    obtain ⟨v, ⟨b, rfl⟩, hv⟩ := h2 1 ⟨1, GaussianInt.toComplex_one⟩
    have hab : a * b = 1 := by
      rw [← GaussianInt.toComplex_mul, ← GaussianInt.toComplex_one] at hv
      exact GaussianInt.toComplex_injective hv
    have hu : IsUnit a := IsUnit.of_mul_eq_one b hab
    rw [← Zsqrtd.norm_eq_one_iff' (by norm_num), Zsqrtd.norm_def] at hu
    have hre : a.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg a.im]
    have him : a.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg a.re]
    have hre' : -1 ≤ a.re ∧ a.re ≤ 1 := by constructor <;> nlinarith
    have him' : -1 ≤ a.im ∧ a.im ≤ 1 := by constructor <;> nlinarith
    obtain ⟨r, i⟩ := a
    simp only at hre' him' hu
    obtain ⟨hr1, hr2⟩ := hre'
    obtain ⟨hi1, hi2⟩ := him'
    rw [GaussianInt.toComplex_def']
    interval_cases r <;> interval_cases i <;> first | (norm_num at hu; done) | norm_num
  · have hunit : ∀ u v : GaussianInt, u * v = 1 →
        (∀ w ∈ kratka, (u : ℂ) * w ∈ kratka) ∧ (∀ w ∈ kratka, ∃ x ∈ kratka, (u : ℂ) * x = w) := by
      intro u v huv
      refine ⟨fun w ⟨b, hb⟩ => ⟨u * b, by rw [GaussianInt.toComplex_mul, hb]⟩, ?_⟩
      rintro w ⟨b, rfl⟩
      refine ⟨(v * b : GaussianInt), ⟨v * b, rfl⟩, ?_⟩
      rw [← GaussianInt.toComplex_mul, ← mul_assoc, huv, one_mul]
    rintro (rfl | rfl | rfl | rfl)
    · simpa using hunit 1 1 (by decide)
    · simpa using hunit (-1) (-1) (by decide)
    · have := hunit ⟨0, 1⟩ ⟨0, -1⟩ (by decide)
      simpa [GaussianInt.toComplex_def'] using this
    · have := hunit ⟨0, -1⟩ ⟨0, 1⟩ (by decide)
      simpa [GaussianInt.toComplex_def'] using this

/-- **I-04.26** (l. 380) „poza 2, 3 i 5 wszystkie stoją w ośmiu kolumnach. … W kolumnie siódemki
stoi sześć pierwszych jedna pod drugą, od 7 do 157. W kolumnie dziewiętnastki 259, 289 i 319 są
złożone, trzy dziury z rzędu.” -/
theorem I_04_26 :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 →
      p % 30 ∈ [1, 7, 11, 13, 17, 19, 23, 29]) ∧
    [7, 37, 67, 97, 127, 157].all primeB = true ∧ primeB 187 = false ∧
    ((259 : ℕ) = 7 * 37 ∧ (289 : ℕ) = 17 * 17 ∧ (319 : ℕ) = 11 * 29) ∧
    primeB 229 = true ∧ primeB 349 = true := by
  refine ⟨fun p hp h2 h3 h5 => ?_, by decide +kernel, by decide +kernel, by decide,
    by decide +kernel, by decide +kernel⟩
  have hc : Nat.Coprime p 30 := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have hle : p ≤ 30 := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> first | omega | (norm_num at hp)
  have hc' : Nat.Coprime (p % 30) 30 := by
    rw [Nat.Coprime, ← Nat.gcd_rec]; exact hc.symm
  have hlt : p % 30 < 30 := Nat.mod_lt _ (by norm_num)
  generalize p % 30 = r at hc' hlt ⊢
  interval_cases r <;> simp_all (config := { decide := true })

/-- **I-04.27** (l. 380) „Narysujmy pierwsze Gaussa na płaszczyźnie. Obraz ma osiem symetrii
kwadratu”.  Zbiór pierwszych Gaussa jest zamknięty na obrót o ćwierć (mnożenie przez `i`)
i na odbicie (sprzężenie) — te dwa ruchy generują 8 symetrii kwadratu. -/
theorem I_04_27 (p : GaussianInt) (hp : Prime p) : Prime ((⟨0, 1⟩ : GaussianInt) * p) ∧ Prime (star p) := by
  constructor
  · have hu : IsUnit (⟨0, 1⟩ : GaussianInt) := IsUnit.of_mul_eq_one (⟨0, -1⟩ : GaussianInt) (by decide)
    obtain ⟨u, hu⟩ := hu
    have : Associated p ((⟨0, 1⟩ : GaussianInt) * p) := ⟨u, by rw [← hu, mul_comm]⟩
    exact this.prime hp
  · have := (MulEquiv.prime_iff (starRingAut (R := GaussianInt))).mpr hp
    simpa using this

end LekcjaModulo.Czesc1

/-! ## Kontrola aksjomatów -/
#print axioms LekcjaModulo.Czesc1.primeB_iff
#print axioms LekcjaModulo.Czesc1.count_hits
#print axioms LekcjaModulo.Czesc1.P_2
#print axioms LekcjaModulo.Czesc1.P_R1
#print axioms LekcjaModulo.Czesc1.P_R1'
#print axioms LekcjaModulo.Czesc1.P_R2
#print axioms LekcjaModulo.Czesc1.P_R3
#print axioms LekcjaModulo.Czesc1.P_R5
#print axioms LekcjaModulo.Czesc1.I_01_1
#print axioms LekcjaModulo.Czesc1.I_01_2
#print axioms LekcjaModulo.Czesc1.I_01_5
#print axioms LekcjaModulo.Czesc1.I_01_6
#print axioms LekcjaModulo.Czesc1.I_01_8
#print axioms LekcjaModulo.Czesc1.I_01_9
#print axioms LekcjaModulo.Czesc1.I_01_10
#print axioms LekcjaModulo.Czesc1.I_01_12
#print axioms LekcjaModulo.Czesc1.I_02_1
#print axioms LekcjaModulo.Czesc1.I_02_3
#print axioms LekcjaModulo.Czesc1.I_02_4
#print axioms LekcjaModulo.Czesc1.I_02_5
#print axioms LekcjaModulo.Czesc1.I_02_7
#print axioms LekcjaModulo.Czesc1.I_02_8
#print axioms LekcjaModulo.Czesc1.I_02_8'
#print axioms LekcjaModulo.Czesc1.I_02_9
#print axioms LekcjaModulo.Czesc1.I_02_12
#print axioms LekcjaModulo.Czesc1.I_02_14
#print axioms LekcjaModulo.Czesc1.I_02_13
#print axioms LekcjaModulo.Czesc1.I_02_15
#print axioms LekcjaModulo.Czesc1.I_02_16
#print axioms LekcjaModulo.Czesc1.I_02_17
#print axioms LekcjaModulo.Czesc1.I_03_1
#print axioms LekcjaModulo.Czesc1.I_03_4
#print axioms LekcjaModulo.Czesc1.nawin_inj
#print axioms LekcjaModulo.Czesc1.I_03_6
#print axioms LekcjaModulo.Czesc1.I_03_5
#print axioms LekcjaModulo.Czesc1.I_03_7
#print axioms LekcjaModulo.Czesc1.I_03_8
#print axioms LekcjaModulo.Czesc1.I_03_9
#print axioms LekcjaModulo.Czesc1.I_03_9'
#print axioms LekcjaModulo.Czesc1.R_I_11
#print axioms LekcjaModulo.Czesc1.I_03_10
#print axioms LekcjaModulo.Czesc1.I_03_13
#print axioms LekcjaModulo.Czesc1.I_03_16
#print axioms LekcjaModulo.Czesc1.I_04_1
#print axioms LekcjaModulo.Czesc1.I_04_2
#print axioms LekcjaModulo.Czesc1.I_04_3
#print axioms LekcjaModulo.Czesc1.I_04_5
#print axioms LekcjaModulo.Czesc1.I_04_7
#print axioms LekcjaModulo.Czesc1.I_04_8
#print axioms LekcjaModulo.Czesc1.I_04_16
#print axioms LekcjaModulo.Czesc1.I_04_17
#print axioms LekcjaModulo.Czesc1.I_04_18
#print axioms LekcjaModulo.Czesc1.I_04_19
#print axioms LekcjaModulo.Czesc1.I_04_20
#print axioms LekcjaModulo.Czesc1.I_04_22
#print axioms LekcjaModulo.Czesc1.I_04_23
#print axioms LekcjaModulo.Czesc1.I_04_26
#print axioms LekcjaModulo.Czesc1.I_04_27
