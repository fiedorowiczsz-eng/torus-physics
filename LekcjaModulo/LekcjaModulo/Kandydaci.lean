/-
# „Lekcja modulo” — kandydaci z grafu przejść

Plik powstał z analizy grafu przejść (`slownik-modulo/graf-przejsc-analiza.md`).
Każde twierdzenie łączy dwa (albo więcej) odległe miejsca książki, które graf wskazał jako
„ten sam obiekt” albo „łańcuch bez krawędzi”. Twierdzenia korzystają wprost z twierdzeń
książki, więc połączenie jest sprawdzone maszynowo, a nie tylko opisane.

Zasady: bez `sorry`/`admit`/własnych aksjomatów, bez `Float`, bez `native_decide`;
fazy jako ułamki obrotu (ℝ/ℤ) albo dokładne kąty (π = pół obrotu). Na końcu `#print axioms`.

Status kandydatów (✅ udowodniony / ❌ fałsz z kontrprzykładem) — w docstringach.
-/
import LekcjaModulo.Czesc1
import LekcjaModulo.Czesc2
import LekcjaModulo.Czesc3
import LekcjaModulo.Czesc4
import LekcjaModulo.Czesc5
import LekcjaModulo.EpilogDodatki

set_option autoImplicit false

namespace LekcjaModulo.Kandydaci

open LekcjaModulo Real

/-! ## K1. Epilog E-1 i rozdz. 3 I-03.6 to jedno zdanie o jednym obiekcie -/

/-- **K1** ✅ (I-03.6 ↔ E-1). Nawinięcie stopnia `n` (mapa `x ↦ n·x` na okręgu) jest rozkładalne
w sensie rozdz. 3 (`rozkladalne`: równość odwzorowań okręgu) dokładnie wtedy, gdy rozkłada się
w sensie Epilogu (równość „z dokładnością do pełnych obrotów” w każdym punkcie). Oba miejsca
udowodniono w Lean niezależnie; tu widać, że to ten sam obieg. -/
theorem K1_rozdz3_to_epilog (n : ℕ) (hn : 2 ≤ n) :
    Czesc1.rozkladalne n ↔ ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧
      ∀ x : ℝ, ∃ k : ℤ, (n : ℝ) * x - (a : ℝ) * ((b : ℝ) * x) = k := by
  rw [← not_iff_not, Czesc1.I_03_6 n hn, EpilogDodatki.E_1 n hn]

/-! ## K2. Spotkania wskazówek (rozdz. 1) = punkty okresowe chaosu (rozdz. 7) -/

/-- **K2** ✅ (I-01.2, I-01.12, II-07). Punkty stałe nawinięcia stopnia `m`, czyli położenia
`s ∈ [0, 1)` obrotu z `m·s ≡ s` (modulo pełny obrót), są dokładnie `m − 1`. Przypadek `m = 12`
to jedenaście spotkań wskazówek zegara (rozdz. 1), a przypadek `m = 2ᵏ` to punkty, które
podwajanie (rozdz. 7) przywraca po `k` krokach. Jeden rachunek: `(m − 1)·s` całkowite. -/
theorem K2_punkty_stale (m : ℕ) (hm : 2 ≤ m) :
    Set.ncard {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ j : ℤ, (m : ℝ) * s - s = j} = m - 1 := by
  have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hset : {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ j : ℤ, (m : ℝ) * s - s = j} =
      {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ j : ℤ, ((m - 1 : ℕ) : ℝ) * s = j} := by
    ext s
    simp only [Set.mem_ofPred_eq, hc, sub_mul, one_mul]
  rw [hset]
  exact Czesc1.count_hits (m - 1) (by omega)

/-- **K2a** ✅ Zegar: przekładnia 12:1 ma 11 punktów stałych (11 spotkań wskazówek, I-01.2). -/
theorem K2a_zegar :
    Set.ncard {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ j : ℤ, ((12 : ℕ) : ℝ) * s - s = j} = 11 :=
  K2_punkty_stale 12 (by norm_num)

/-- **K2b** ✅ Podwajanie: położeń, które `k` podwojeń (`k ≥ 1`) przywraca na miejsce, jest
dokładnie `2ᵏ − 1` (II-07: podwajanie = nawinięcie stopnia 2 czytane krok po kroku). -/
theorem K2b_podwajanie (k : ℕ) (hk : 1 ≤ k) :
    Set.ncard {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ j : ℤ, ((2 ^ k : ℕ) : ℝ) * s - s = j} = 2 ^ k - 1 :=
  K2_punkty_stale (2 ^ k) (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk)

/-- **K2c** ✅ Ten sam warunek na okręgu `ℝ/ℤ`: `s` wraca po `k` podwojeniach
(`2ᵏ • s = s` w `ℝ/ℤ`) ⇔ `2ᵏ·s − s` jest całkowite. -/
theorem K2c_na_okregu (k : ℕ) (s : ℝ) :
    (2 ^ k : ℕ) • ((s : ℝ) : Czesc1.Okrag) = (s : Czesc1.Okrag) ↔
      ∃ j : ℤ, ((2 ^ k : ℕ) : ℝ) * s - s = j := by
  rw [← AddCircle.coe_nsmul, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul]
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, hj.symm⟩

/-! ## K3. Podwajanie (rozdz. 7) to nawinięcie stopnia 2 (rozdz. 3) złożone k razy -/

/-- **K3** ✅ (I-03.4 → II-07.1). `k` kroków podwajania to jedno nawinięcie stopnia `2ᵏ`:
krotności nawinięć się mnożą (I-03.4). -/
theorem K3_podwajanie_to_nawiniecie (k : ℕ) :
    (Czesc1.nawin 2)^[k] = Czesc1.nawin (2 ^ k) := by
  induction k with
  | zero =>
    funext x
    simp [Czesc1.nawin]
  | succ k ih =>
    rw [Function.iterate_succ', ih, (Czesc1.I_03_4 2 (2 ^ k)).1, pow_succ, Nat.mul_comm 2]

/-- **K3a** ✅ Rozjazd z rozdz. 7 (II-07.1) zapisany przez nawinięcia z rozdz. 3: dwa starty
różniące się o `1/2ⁿ⁺¹` obrotu po `n` podwojeniach stoją dokładnie pół obrotu od siebie. -/
theorem K3a_rozjazd (x : ℝ) (n : ℕ) :
    (Czesc1.nawin 2)^[n] ((x + 1 / 2 ^ (n + 1) : ℝ) : Czesc1.Okrag) -
      (Czesc1.nawin 2)^[n] ((x : ℝ) : Czesc1.Okrag) = (((1 : ℝ) / 2 : ℝ) : Czesc1.Okrag) := by
  rw [K3_podwajanie_to_nawiniecie]
  exact Czesc2.II_07_1 x n

/-! ## K4. Pękanie na kratce Gaussa = ćwierćobrót w zegarze o p kreskach -/

/-- Pomocnicze: w ciele `ZMod p` (`p` nieparzysta pierwsza) rząd 4 ⇔ kwadrat równy −1. -/
theorem rzad_cztery_iff (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (x : ZMod p) :
    orderOf x = 4 ↔ x * x = -1 := by
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le (Ne.symm h2)⟩
  have hne : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
  constructor
  · intro h
    have h4 : x ^ 4 = 1 := by rw [← h]; exact pow_orderOf_eq_one x
    have h2' : x ^ 2 ≠ 1 := by
      intro hx
      have := orderOf_dvd_of_pow_eq_one hx
      rw [h] at this
      norm_num at this
    have hsq : (x ^ 2) * (x ^ 2) = 1 := by rw [← pow_add]; exact h4
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1
    · exact absurd h1 h2'
    · rw [← h1, sq]
  · intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hx2 : x ^ 2 = -1 := by rw [sq, h]
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := x)
      (by rw [pow_one, hx2]; exact hne)
      (by rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hx2]; norm_num)
    simpa using this

/-- **K4** ✅ (I-04.3, I-04.20, III-09.23, III-09.28). Dla nieparzystej pierwszej `p` trzy zdania
są równoważne: (a) `p` pęka na kratce Gaussa ℤ[i]; (b) charakter χ₄ daje `p` plus; (c) zegar
mnożenia reszt modulo `p` ma własny ćwierćobrót — resztę `x` o tym samym okresie powrotu co
`i` (rząd 4, I-04.3). Modulo 5 tym ćwierćobrotem jest 2 (III-09.28: „2 to *i*”). -/
theorem K4_pekanie_to_cwiercobrot (p : ℕ) [hp : Fact p.Prime] (hodd : p % 2 = 1) :
    (¬ Prime (p : GaussianInt) ↔ ZMod.χ₄ (p : ZMod 4) = 1) ∧
    (ZMod.χ₄ (p : ZMod 4) = 1 ↔ ∃ x : ZMod p, orderOf x = orderOf Complex.I) := by
  have h2 : p ≠ 2 := by rintro rfl; norm_num at hodd
  have hI : orderOf Complex.I = 4 := Czesc1.I_04_3.2.2.2.2
  refine ⟨((Czesc3.III_09_23 p hodd).1).symm, ?_⟩
  rw [(Czesc3.III_09_23 p hodd).1, hI]
  have hg := GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p
  rw [hg]
  have hsq := ZMod.exists_sq_eq_neg_one_iff (p := p)
  constructor
  · intro h
    obtain ⟨r, hr⟩ := hsq.mpr h
    exact ⟨r, (rzad_cztery_iff p h2 r).mpr hr.symm⟩
  · rintro ⟨x, hx⟩
    exact hsq.mp ⟨x, ((rzad_cztery_iff p h2 x).mp hx).symm⟩

/-- **K4a** ✅ Przykład z ramki III-09.28: modulo 5 reszta 2 ma okres powrotu 4, jak `i`. -/
instance fakt_piec : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem dwa_razy_dwa_mod_5 : (2 : ZMod 5) * 2 = -1 := by decide

theorem K4a_dwojka_mod_5 : orderOf (2 : ZMod 5) = orderOf Complex.I := by
  rw [Czesc1.I_04_3.2.2.2.2]
  exact (rzad_cztery_iff 5 (by norm_num) 2).mpr dwa_razy_dwa_mod_5

/-! ## K5. Frustracja trzech wskazówek (rozdz. 16) = równowaga trzech ścianek (V-0.3) -/

/-- **K5** ✅ (V-16.4 ↔ V-0.3). Koszt sfrustrowanej trójki to `3/2` plus połowa kwadratu
długości wypadkowej trzech jednostkowych strzałek `(cos θₖ, sin θₖ)`. -/
theorem K5_koszt_to_wypadkowa (θ1 θ2 θ3 : ℝ) :
    Czesc5.kosztTr θ1 θ2 θ3 =
      3 / 2 + ((cos θ1 + cos θ2 + cos θ3) ^ 2 + (sin θ1 + sin θ2 + sin θ3) ^ 2) / 2 := by
  have h1 := sin_sq_add_cos_sq θ1
  have h2 := sin_sq_add_cos_sq θ2
  have h3 := sin_sq_add_cos_sq θ3
  simp only [Czesc5.kosztTr, cos_sub]
  linear_combination (-1 / 2 : ℝ) * (h1 + h2 + h3)

/-- **K5a** ✅ Minimum frustracji (koszt `3/2`, V-16.4) ⇔ wypadkowa zero, czyli dokładnie warunek
równowagi trzech równych napięć z V-0.3. -/
theorem K5a_minimum_iff_rownowaga (θ1 θ2 θ3 : ℝ) :
    Czesc5.kosztTr θ1 θ2 θ3 = 3 / 2 ↔
      cos θ1 + cos θ2 + cos θ3 = 0 ∧ sin θ1 + sin θ2 + sin θ3 = 0 := by
  rw [K5_koszt_to_wypadkowa]
  constructor
  · intro h
    have hs : (cos θ1 + cos θ2 + cos θ3) ^ 2 + (sin θ1 + sin θ2 + sin θ3) ^ 2 = 0 := by linarith
    have ha := sq_nonneg (cos θ1 + cos θ2 + cos θ3)
    have hb := sq_nonneg (sin θ1 + sin θ2 + sin θ3)
    constructor
    · exact (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    · exact (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  · rintro ⟨ha, hb⟩
    rw [ha, hb]; norm_num

/-- **K5b** ✅ Łańcuch V-16.4 → K5a → V-0.3: w minimum frustracji strzałki dwóch pierwszych
wskazówek (jako liczby zespolone `e^{iθ}`) tworzą kąt dokładnie ⅓ obrotu (`2π/3`). -/
theorem K5b_minimum_daje_trzecia_obrotu (θ1 θ2 θ3 : ℝ) (h : Czesc5.kosztTr θ1 θ2 θ3 = 3 / 2) :
    InnerProductGeometry.angle (Complex.exp (θ1 * Complex.I)) (Complex.exp (θ2 * Complex.I)) =
      2 * π / 3 := by
  obtain ⟨hc, hs⟩ := (K5a_minimum_iff_rownowaga θ1 θ2 θ3).mp h
  have hsum : Complex.exp (θ1 * Complex.I) + Complex.exp (θ2 * Complex.I) +
      Complex.exp (θ3 * Complex.I) = 0 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.zero_re]; exact hc
    · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.zero_im]; exact hs
  exact (Czesc5.V_0_3 _ _ _ (Complex.norm_exp_ofReal_mul_I θ1) (Complex.norm_exp_ofReal_mul_I θ2)
    (Complex.norm_exp_ofReal_mul_I θ3) hsum).2

/-! ## K6. Drganie kratki (rozdz. 9) = obieg na obwarzanku (rozdz. 3) -/

/-- **K6** ✅ (III-09.2 → I-03.9). Koszt drgania kratki `m² + n²` jest jednorodny stopnia 2
(III-09.2: „dwa razy gęstsza fala to cztery razy większy koszt”), więc twierdzenie o najtańszych
obiegach z rozdz. 3 (I-03.9) działa wprost: najtańsze niezerowe drganie ma liczby fal bez
wspólnego dzielnika. Gęstsza fala to ten sam obieg powtórzony. -/
theorem K6_drganie_nieskracalne (n m : ℤ) (hnm : (n, m) ≠ (0, 0))
    (hmin : ∀ n' m' : ℤ, (n', m') ≠ (0, 0) →
      (n : ℝ) ^ 2 + (m : ℝ) ^ 2 ≤ (n' : ℝ) ^ 2 + (m' : ℝ) ^ 2) :
    Int.gcd n m = 1 := by
  refine Czesc1.I_03_9 (fun n m => (n : ℝ) ^ 2 + (m : ℝ) ^ 2) ?_ ?_ n m hnm hmin
  · intro d a b
    have := (Czesc3.III_09_2 a b d).1
    show ((d * a : ℤ) : ℝ) ^ 2 + ((d * b : ℤ) : ℝ) ^ 2 = (d : ℝ) ^ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)
    exact_mod_cast this
  · intro a b hab
    have : a ≠ 0 ∨ b ≠ 0 := by
      by_cases ha : a = 0
      · exact Or.inr fun hb => hab (by rw [ha, hb])
      · exact Or.inl ha
    show (0 : ℝ) < (a : ℝ) ^ 2 + (b : ℝ) ^ 2
    rcases this with ha | hb
    · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      have : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (b : ℝ)]
    · have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      have : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (a : ℝ)]

/-! ## K7. Tarcza + licznik obiegów = dzielenie z resztą (prolog P-R1 i rozdz. 13) -/

/-- **K7** ✅ (P-R1', IV-13.8). Tarcza o 12 kreskach (reszta, `ZMod 12`) razem z licznikiem
obiegów (`a / 12`) wyznacza liczbę jednoznacznie; sama tarcza nie (IV-13.8: `n` i `n + 12`
wyglądają tak samo). To dokładnie dzielenie z resztą `x = n·T + r` z prologu. -/
theorem K7_tarcza_i_licznik (a b : ℤ) :
    a = b ↔ (a : ZMod 12) = (b : ZMod 12) ∧ a / 12 = b / 12 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hr, hn⟩
    rw [ZMod.intCast_eq_intCast_iff'] at hr
    push_cast at hr
    omega

/-- **K7a** ✅ Sama tarcza nie wystarcza (IV-13.8): `0` i `12` mają tę samą resztę, różne liczniki. -/
theorem K7a_sama_tarcza : ((0 : ℤ) : ZMod 12) = ((12 : ℤ) : ZMod 12) ∧ (0 : ℤ) / 12 ≠ 12 / 12 := by
  refine ⟨?_, by decide⟩
  have := Czesc4.IV_13_8 0
  simpa using this.symm

/-! ## K8. ❌ Najtańszy obieg z holonomiami nie musi być nieskracalny -/

/-- Energia nawinięcia z holonomiami `a = ⅙`, `b = ½`: `D² = (r + ⅙)²/y + y·(s + ½)²`, `y > 0` —
stosunek długości obiegów (postać z hasła `energia_nawiniecia` grafu pojęć, `slownik-modulo/graf.yaml`;
w kanonie DTE `forced-chain`). W książce (rozdz. 3, l. 280–286) koszt jest bez holonomii. -/
noncomputable def D2 (y : ℝ) (r s : ℤ) : ℝ := ((r : ℝ) + 1 / 6) ^ 2 / y + y * ((s : ℝ) + 1 / 2) ^ 2

/-- **K8** ❌ (I-03.9 przeniesione na `D²`). Hipoteza „najtańszy obieg w energii z holonomiami ma
liczby okrążeń bez wspólnego dzielnika” jest fałszywa w dosłownym brzmieniu: (1) `D²` nie jest
jednorodna stopnia 2 (holonomie przesuwają kratkę), więc I-03.9 nie stosuje się; (2) minimum
`D²` przyjmuje obieg `(0, 0)` — wartość `1/(36y) + y/4`, ta sama, którą hasło `najtanszy_obieg` grafu
pojęć podaje jako „min D²” — a `nwd(0, 0) = 0 ≠ 1`.
Najtańszy jest tu obieg bez okrążeń, a drogę wyznacza sama holonomia. -/
theorem K8_holonomie_lamia_jednorodnosc (y : ℝ) (hy : 0 < y) :
    D2 y (2 * 1) (2 * 0) ≠ (2 : ℝ) ^ 2 * D2 y 1 0 ∧
    (∀ r s : ℤ, D2 y 0 0 ≤ D2 y r s) ∧
    D2 y 0 0 = 1 / (36 * y) + y / 4 ∧
    Int.gcd 0 0 ≠ 1 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · simp only [D2]
    push_cast
    intro h
    field_simp at h
    nlinarith [hy]
  · intro r s
    simp only [D2]
    have hr : (1 / 6 : ℝ) ^ 2 ≤ ((r : ℝ) + 1 / 6) ^ 2 := by
      rcases le_or_gt 0 r with h | h
      · have : (0 : ℝ) ≤ r := by exact_mod_cast h
        nlinarith
      · have : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
        nlinarith
    have hs : (1 / 2 : ℝ) ^ 2 ≤ ((s : ℝ) + 1 / 2) ^ 2 := by
      rcases le_or_gt 0 s with h | h
      · have : (0 : ℝ) ≤ s := by exact_mod_cast h
        nlinarith
      · have : (s : ℝ) ≤ -1 := by exact_mod_cast (show s ≤ -1 by omega)
        nlinarith
    have e : (((0 : ℤ) : ℝ) + 1 / 6) ^ 2 / y + y * (((0 : ℤ) : ℝ) + 1 / 2) ^ 2 =
        (1 / 6 : ℝ) ^ 2 / y + y * (1 / 2 : ℝ) ^ 2 := by simp
    rw [e]
    have h1 : (1 / 6 : ℝ) ^ 2 / y ≤ ((r : ℝ) + 1 / 6) ^ 2 / y := div_le_div_of_nonneg_right hr hy.le
    have h2 : y * (1 / 2 : ℝ) ^ 2 ≤ y * ((s : ℝ) + 1 / 2) ^ 2 := mul_le_mul_of_nonneg_left hs hy.le
    linarith
  · simp only [D2]; push_cast; field_simp; ring

/-! ## K9. Bell z części II i Bell z części IV to jedno twierdzenie -/

open MeasureTheory in
/-- **K9** ✅ (IV-14.8 → II-05.14). Twierdzenie Bella z rozdz. 5 (ukryty zegar o skończenie wielu
ustawieniach z wagami `w`) to szczególny przypadek wersji z rozdz. 14 (dowolna miara): wagi
`w` to miara `Σ w(l)·δ_l`. W książce oba dowody są niezależne; tu wersja z rozdz. 5 wynika
z rozdz. 14 jednym krokiem. -/
theorem K9_bell_skonczony_z_ogolnego {Λ : Type*} [Fintype Λ] (w : Λ → ℝ) (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l = 1)
    (A0 A1 B0 B1 : Λ → ℝ)
    (hA0 : ∀ l, A0 l = 1 ∨ A0 l = -1) (hA1 : ∀ l, A1 l = 1 ∨ A1 l = -1)
    (hB0 : ∀ l, B0 l = 1 ∨ B0 l = -1) (hB1 : ∀ l, B1 l = 1 ∨ B1 l = -1) :
    |∑ l, w l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)| ≤ 2 := by
  let _ : MeasurableSpace Λ := ⊤
  have : MeasurableSingletonClass Λ := ⟨fun _ => trivial⟩
  set μ : Measure Λ := Measure.sum (fun l => ENNReal.ofReal (w l) • Measure.dirac l) with hμ
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => hw l), hs, ENNReal.ofReal_one]
  have ab : ∀ f : Λ → ℝ, (∀ l, f l = 1 ∨ f l = -1) → ∀ l, |f l| ≤ 1 := by
    intro f hf l; rcases hf l with h | h <;> rw [h] <;> norm_num
  have h := LekcjaModulo.Czesc4.IV_14_8 μ A0 A1 B0 B1 (ab _ hA0) (ab _ hA1) (ab _ hB0) (ab _ hB1)
  have hint : ∀ f : Λ → ℝ, ∫ l, f l ∂μ = ∑ l, w l * f l := by
    intro f
    rw [hμ, integral_sum_measure Integrable.of_finite, tsum_fintype]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw l), smul_eq_mul]
  rw [hint] at h
  exact h

/-- **K9a** ✅ Wypowiedź II-05.14 i K9 są identyczne (oba dowody to dowody tego samego zdania),
więc twierdzenie z rozdz. 5 jest dokładnie przypadkiem twierdzenia z rozdz. 14. -/
theorem K9a_ta_sama_wypowiedz.{u} :
    @Czesc2.II_05_14.{u} = @K9_bell_skonczony_z_ogolnego.{u} := rfl

end LekcjaModulo.Kandydaci

open LekcjaModulo.Kandydaci in
section
#print axioms K1_rozdz3_to_epilog
#print axioms K2_punkty_stale
#print axioms K2a_zegar
#print axioms K2b_podwajanie
#print axioms K2c_na_okregu
#print axioms K3_podwajanie_to_nawiniecie
#print axioms K3a_rozjazd
#print axioms rzad_cztery_iff
#print axioms K4_pekanie_to_cwiercobrot
#print axioms K4a_dwojka_mod_5
#print axioms K5_koszt_to_wypadkowa
#print axioms K5a_minimum_iff_rownowaga
#print axioms K5b_minimum_daje_trzecia_obrotu
#print axioms K6_drganie_nieskracalne
#print axioms K7_tarcza_i_licznik
#print axioms K7a_sama_tarcza
#print axioms K8_holonomie_lamia_jednorodnosc
#print axioms K9_bell_skonczony_z_ogolnego
#print axioms K9a_ta_sama_wypowiedz
#print axioms dwa_razy_dwa_mod_5
end
