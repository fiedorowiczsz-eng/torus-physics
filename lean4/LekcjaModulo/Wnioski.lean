/-
# Wnioski — wyspy w łańcuch (agent wnioskujący, 22.11.2026)

Plik dowodzi wniosków książki **z jej przesłanek**: każde twierdzenie `W_…` w docstringu ma linię

    Łańcuch: <przesłanka> ⇒ <wniosek>  [rodzaj]

gdzie `rodzaj` to
* `dokładnie`  — wypowiedź `W_…` to dosłownie wypowiedź twierdzenia-wniosku (`type_of% @X`),
  a dowód używa twierdzenia-przesłanki (i nie używa wniosku);
* `odwrotnie`  — książka idzie od przykładu do reguły; tu przykład wyprowadzono z reguły
  (wypowiedź = wypowiedź przykładu, dowód używa reguły);
* `pełne zdanie` — twierdzenie-wniosek w Leanie mówi mniej niż zdanie książki; `W_…` dowodzi
  całego zdania, używając przesłanki;
* `odesłanie` — powtórzenie: ta sama wypowiedź wyprowadzona z jednego twierdzenia-źródła.

Lematy-matki (rodzina „obrót o ułamek obrotu i jego okres powrotu”) mają przedrostek `M`.
Zasada 11: bez `Float`; kąty jako ułamki obrotu (okrąg `ℝ/ℤ`, `AddCircle 1`).
Bez `sorry`, `admit`, `axiom`, `native_decide`. Na końcu `#print axioms` dla każdego twierdzenia.
Cudze pliki Lean nie są edytowane; tylko importowane.
-/
import LekcjaModulo.Czesc1
import LekcjaModulo.Czesc2
import LekcjaModulo.Czesc3
import LekcjaModulo.Czesc4
import LekcjaModulo.Czesc5
import LekcjaModulo.EpilogDodatki
import LekcjaModulo.Naprawy
import LekcjaModulo.Petla.P2
import LekcjaModulo.Petla.P3
import LekcjaModulo.Petla.P4
import LekcjaModulo.Petla.P6
import LekcjaModulo.Petla.P7

namespace LekcjaModulo.Wnioski

open LekcjaModulo

/-! ## Lematy-matki: obrót o ułamek obrotu i jego okres powrotu -/

/-- Okrąg faz: `ℝ/ℤ`, pełny obrót = 1. -/
abbrev Okrag := AddCircle (1 : ℝ)

/-- **M0 (najkrótszy powrót wyznacza wszystkie powroty).** Jeśli powroty tworzą grupę
(złożenie dwóch powrotów i powrót wstecz są powrotami), a `τ > 0` jest najkrótszym dodatnim
powrotem, to każdy powrót jest całkowitą wielokrotnością `τ`. To dzielenie z resztą
`t = n·τ + r` z prologu: reszta `r` też byłaby powrotem, krótszym niż `τ`, więc `r = 0`. -/
theorem M0_najkrotszy_powrot (P : AddSubgroup ℝ) {τ : ℝ} (hτ : 0 < τ) (hτP : τ ∈ P)
    (hmin : ∀ t ∈ P, 0 < t → τ ≤ t) : ∀ t ∈ P, ∃ j : ℤ, t = j * τ := by
  intro t ht
  refine ⟨⌊t / τ⌋, ?_⟩
  set j := ⌊t / τ⌋
  have hr : t - j * τ ∈ P := by
    have : (j : ℝ) * τ = j • τ := (zsmul_eq_mul τ j).symm
    rw [this]
    exact P.sub_mem ht (P.zsmul_mem hτP j)
  have h1 : (j : ℝ) ≤ t / τ := Int.floor_le _
  have h2 : t / τ < j + 1 := Int.lt_floor_add_one _
  have h1' : (j : ℝ) * τ ≤ t := by rwa [le_div_iff₀ hτ] at h1
  have h2' : t < (j + 1) * τ := by rwa [div_lt_iff₀ hτ] at h2
  by_contra hne
  have hpos : 0 < t - j * τ := by
    rcases lt_or_eq_of_le h1' with h | h
    · linarith
    · exact absurd h.symm hne
  have := hmin _ hr hpos
  nlinarith

/-- **M1 (okres powrotu obrotu o ułamek).** Obrót o ułamek `m/q` obrotu (ułamek nieskracalny)
wraca na start po `n` krokach dokładnie wtedy, gdy `q ∣ n`. Rozdz. 1: skoki o `1/d`;
rozdz. 7: podwajanie (mianownik `2ᵉ`); rozdz. 17: ćwierćobrót. -/
theorem M1_powrot_ulamka {m : ℤ} {q : ℕ} (hq : 0 < q) (h : m.natAbs.gcd q = 1) (n : ℕ) :
    n • ((((m : ℝ) / q : ℝ)) : Okrag) = 0 ↔ q ∣ n := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
  have := AddCircle.addOrderOf_div_of_gcd_eq_one' (p := (1 : ℝ)) hq h
  simp only [mul_one] at this
  rw [this]

/-- **M2 (okres dzieli każdy powrót, wersja mnożenia).** W każdym zegarze mnożenia
(`ZMod`, ćwierćobroty w `ℂ`, macierze kota) `xⁿ = 1 ⇔ okres x ∣ n`. -/
theorem M2_okres_dzieli {G : Type*} [Monoid G] (x : G) (n : ℕ) :
    x ^ n = 1 ↔ orderOf x ∣ n :=
  orderOf_dvd_iff_pow_eq_one.symm

/-- **M3 (ten sam okres ⇒ przepis na obroty).** Jeśli okres `h` dzieli okres `g`, to przepis
`gᵏ ↦ hᵏ` jest dobrze określony: dwa zapisy tego samego `gᵏ` dają to samo `hᵏ`.
To jest mechanizm charakteru (rozdz. 9): `2 ↦ i` mod 5, bo 2 i `i` mają okres 4. -/
theorem M3_ten_sam_okres {G H : Type*} [Monoid G] [Monoid H] (g : G) (h : H)
    (hg : IsOfFinOrder g) (hdvd : orderOf h ∣ orderOf g) {j k : ℕ} (e : g ^ j = g ^ k) :
    h ^ j = h ^ k := by
  have e' : j % orderOf g = k % orderOf g := hg.pow_inj_mod.1 e
  have e'' : j % orderOf h = k % orderOf h := Nat.ModEq.of_dvd hdvd e'
  rw [← pow_mod_orderOf h j, e'', pow_mod_orderOf]

/-- **M4 (pół obrotu po `2ᵃ` krokach ⇒ okres `2ᵃ⁺¹`).** Jeśli `2ᵃ` kroków daje minus
(pół obrotu), a minus nie jest jedynką, to okres wynosi dokładnie `2ᵃ⁺¹`. Dla `a = 1`:
ćwierćobrót (`x² = −1`) ma okres 4 — tak samo `i` w `ℂ` (rozdz. 4) i 2 w zegarze mod 5
(rozdz. 9). -/
theorem M4_polobrot {R : Type*} [Ring R] (x : R) (a : ℕ) (hm : (-1 : R) ≠ 1)
    (h : x ^ 2 ^ a = -1) : orderOf x = 2 ^ (a + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow
  · rw [h]; exact hm
  · rw [pow_succ, pow_mul, h]; norm_num

/-- **M4′ (ćwierćobrót ma okres 4).** -/
theorem M4_cwiercobrot {R : Type*} [Ring R] (x : R) (hm : (-1 : R) ≠ 1) (h : x ^ 2 = -1) :
    orderOf x = 4 := by
  have := M4_polobrot x 1 hm (by simpa using h)
  simpa using this

/-! ## Część I -/

/-- **I-01.9 z matki M1** (skoki o `1/d`).
Łańcuch: M1_powrot_ulamka ⇒ I_01_9  [odesłanie] -/
theorem W_I_01_9 : type_of% @Czesc1.I_01_9 := by
  intro d n hd
  have := M1_powrot_ulamka (m := 1) hd (by simp) n
  simpa using this

/-- **I-01.8 z reguły I-01.9** (przykład z reguły): pięć skoków o ⅕ wraca, bo 5 ∣ 5; pięć skoków
o ⅓ to dwa skoki, bo trzy skoki o ⅓ wracają; ⅔ ≠ 0, bo 3 ∤ 2.
Łańcuch: I_01_9 ⇒ I_01_8  [odwrotnie] -/
theorem W_I_01_8 : type_of% @Czesc1.I_01_8 := by
  have r5 := (Czesc1.I_01_9 5 5 (by norm_num)).2 dvd_rfl
  have r3 := (Czesc1.I_01_9 3 3 (by norm_num)).2 dvd_rfl
  have n2 : ¬ (2 : ℕ) • (((1 : ℝ) / (3 : ℕ) : ℝ) : Czesc1.Okrag) = 0 := by
    rw [Czesc1.I_01_9 3 2 (by norm_num)]; norm_num
  have e23 : (((2 : ℝ) / 3 : ℝ) : Czesc1.Okrag) = (2 : ℕ) • (((1 : ℝ) / (3 : ℕ) : ℝ) : Czesc1.Okrag) := by
    rw [← AddCircle.coe_nsmul]; congr 1; norm_num
  push_cast at r5 r3 n2 e23
  refine ⟨r5, ?_, ?_⟩
  · rw [e23, show (5 : ℕ) = 2 + 3 from rfl, add_nsmul, r3, add_zero]
  · rw [e23]; exact n2

/-- Powroty wskazówek zegara: chwile `t`, w których różnica położeń `t − t/12` jest całkowita,
jako podgrupa `ℝ` (przeciwobraz `ℤ` przez `t ↦ t − t/12`). -/
noncomputable def powrotyZegara : AddSubgroup ℝ :=
  AddSubgroup.comap (AddMonoidHom.mk' (fun t : ℝ => t - t / 12) (by intro a b; ring))
    (Int.castAddHom ℝ).range

theorem mem_powrotyZegara (t : ℝ) : t ∈ powrotyZegara ↔ ∃ k : ℤ, t - t / 12 = k := by
  simp only [powrotyZegara, AddSubgroup.mem_comap, AddMonoidHom.mem_range, Int.coe_castAddHom,
    AddMonoidHom.mk'_apply]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

/-- **I-01.2 z I-01.1** (jedenaście spotkań z pierwszego spotkania): skoro najkrótszy powrót to
`12/11 h` (I-01.1), każde spotkanie jest jego wielokrotnością (M0), a w 12 h mieści się ich 11.
Łańcuch: I_01_1 ⇒ I_01_2  [dokładnie] -/
theorem W_I_01_2 : type_of% @Czesc1.I_01_2 := by
  obtain ⟨hτ, hmin, -, -⟩ := Czesc1.I_01_1
  have hτP : (12 / 11 : ℝ) ∈ powrotyZegara := (mem_powrotyZegara _).2 hτ
  have hall := M0_najkrotszy_powrot powrotyZegara (τ := 12 / 11) (by norm_num) hτP
    (fun t ht h0 => hmin t h0 ((mem_powrotyZegara t).1 ht))
  have hset : {t : ℝ | 0 ≤ t ∧ t < 12 ∧ ∃ k : ℤ, t - t / 12 = k} =
      ((Finset.range 11).image (fun j : ℕ => (j : ℝ) * (12 / 11)) : Set ℝ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨h0, h12, hk⟩
      obtain ⟨j, rfl⟩ := hall t ((mem_powrotyZegara t).2 hk)
      have hj0 : (0 : ℝ) ≤ j := by nlinarith
      have hj11 : (j : ℝ) < 11 := by nlinarith
      have hj0' : 0 ≤ j := by exact_mod_cast hj0
      have hj11' : j < 11 := by exact_mod_cast hj11
      refine ⟨j.toNat, by omega, ?_⟩
      have : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
        rw [show ((j.toNat : ℕ) : ℝ) = ((j.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg hj0']
      rw [this]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨by positivity, ?_, ⟨j, by push_cast; ring⟩⟩
      have : (j : ℝ) < 11 := by exact_mod_cast hj
      nlinarith
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have : (a : ℝ) = b := by
      have h := hab
      simp only at h
      nlinarith
    exact_mod_cast this

/-- **I-02.13 z I-02.14** (przykład z reguły okna): ocalałe z sita 30 od 7 do 48 są pierwsze, bo
leżą w oknie `[7, 7²)` i nie dzieli ich żadna pierwsza mniejsza niż 7.
Łańcuch: I_02_14 ⇒ I_02_13  [odwrotnie] -/
theorem W_I_02_13 : type_of% @Czesc1.I_02_13 := by
  rw [List.all_eq_true]
  intro n hn
  simp only [Czesc1.ocalale, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hn
  obtain ⟨⟨h7, h49⟩, hg⟩ := hn
  rw [Czesc1.primeB_iff]
  apply Czesc1.I_02_14 7 n (by omega) (by norm_num; omega)
  intro p hp hp7 hpn
  have h235 : p = 2 ∨ p = 3 ∨ p = 5 := by
    interval_cases p <;> first | omega | (exfalso; revert hp; decide)
  have h30 : p ∣ 30 := by
    rcases h235 with rfl | rfl | rfl <;> norm_num
  have : p ∣ Nat.gcd n 30 := Nat.dvd_gcd hpn h30
  rw [hg] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- **I-02.15 w pełnym brzmieniu z I-02.14**: „Na samym q² czeka pierwszy intruz” — `q²` przechodzi
przez sito pierwszych `< q` i jest złożona (I-02.15), a każda ocalała mniejsza od `q²` jest
pierwsza (I-02.14), więc `q²` jest pierwszą złożoną ocalałą.
Łańcuch: I_02_14 ⇒ I_02_15  [pełne zdanie] -/
theorem W_I_02_15_pierwszy_intruz (q : ℕ) (hq : q.Prime) :
    (∀ p, p.Prime → p < q → ¬ p ∣ q ^ 2) ∧ ¬ (q ^ 2).Prime ∧
    ∀ n, 2 ≤ n → (∀ p, p.Prime → p < q → ¬ p ∣ n) → ¬ n.Prime → q ^ 2 ≤ n := by
  obtain ⟨h1, h2⟩ := Czesc1.I_02_15 q hq
  refine ⟨h1, h2, fun n hn hs hnp => ?_⟩
  by_contra hlt
  exact hnp (Czesc1.I_02_14 q n hn (by omega) hs)

/-- **I-02.22 „Te trzy kroki są pewne”** jako jedno twierdzenie: podzielność to powrót (I-01.9),
liczba bez krótszego powrotu to nawinięcie nierozkładalne (I-03.6), a to dokładnie to, co
przecieka przez sito (I-02.3).
Łańcuch: I_01_9 ⇒ I-02.22, I_03_6 ⇒ I-02.22, I_02_3 ⇒ I-02.22  [pełne zdanie] -/
theorem W_I_02_22_trzy_kroki (n : ℕ) (hn : 2 ≤ n) :
    (n.Prime ↔ ∀ d, 2 ≤ d → d < n → n • (((1 : ℝ) / d : ℝ) : Czesc1.Okrag) ≠ 0) ∧
    (n.Prime ↔ ¬ Czesc1.rozkladalne n) ∧
    (n.Prime ↔ ∀ p, p.Prime → p < n → ¬ p ∣ n) := by
  refine ⟨?_, (Czesc1.I_03_6 n hn).symm, (Czesc1.I_02_3 n hn).symm⟩
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨-, h⟩ d hd hdn hz
    exact h d hd hdn ((Czesc1.I_01_9 d n (by omega)).1 hz)
  · intro h
    exact ⟨hn, fun d hd hdn hdvd => h d hd hdn ((Czesc1.I_01_9 d n (by omega)).2 hdvd)⟩

/-- **I-03.6 z I-03.7** (nierozkładalne ⇔ pierwsze, bo składanie nawinięć mnoży stopnie).
Łańcuch: I_03_7 ⇒ I_03_6  [odwrotnie] -/
theorem W_I_03_6 : type_of% @Czesc1.I_03_6 := by
  intro n hn
  have hr : Czesc1.rozkladalne n ↔ ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b := by
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      exact ⟨a, b, ha, hb, (Czesc1.I_03_7 a b n).1 h.symm⟩
    · rintro ⟨a, b, ha, hb, h⟩
      exact ⟨a, b, ha, hb, ((Czesc1.I_03_7 a b n).2 h).symm⟩
  rw [hr]
  constructor
  · intro h
    by_contra hp
    obtain ⟨m, hm, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 hn hp
    obtain ⟨c, rfl⟩ := hm
    refine h ⟨m, c, hm2, ?_, rfl⟩
    by_contra hc
    interval_cases c <;> omega
  · rintro hp ⟨a, b, ha, hb, rfl⟩
    have := Nat.prime_mul_iff.mp hp
    omega

/-- **Ćwierćobrót jako połowa półobrotu** (rozdz. 4): pierwiastki z obrotu o pół obrotu
`e^{iπ}` to obrót o ćwierć obrotu `e^{iπ/2}` i obrót przeciwny. -/
theorem M_pierwiastek_polobrotu (z : ℂ) :
    z ^ 2 = Complex.exp (Real.pi * Complex.I) ↔
      z = Complex.exp (Real.pi / 2 * Complex.I) ∨ z = -Complex.exp (Real.pi / 2 * Complex.I) := by
  rw [show Complex.exp (Real.pi * Complex.I) = Complex.exp (Real.pi / 2 * Complex.I) ^ 2 by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- **I-04.2 z I-04.1**: minus to pół obrotu (I-04.1), więc ruch, który zrobiony dwa razy daje
minus, to połowa półobrotu: ćwierćobrót `i` albo `−i`.
Łańcuch: I_04_1 ⇒ I_04_2  [dokładnie] -/
theorem W_I_04_2 : type_of% @Czesc1.I_04_2 := by
  refine ⟨fun x => sq_nonneg x, fun z => ?_⟩
  have hq : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := by
    rw [show (Real.pi : ℂ) / 2 * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [← Czesc1.I_04_1.1, M_pierwiastek_polobrotu, hq]

/-- **I-04.17 z I-04.16**: iloczyn `(2 + i)(2 − i) = 5` w `ℂ` (I-04.16) przenosi się na kratkę
Gaussa, a długość `√5 ≠ 1` czynnika mówi, że nie jest on odwracalny (odwracalne mają długość 1).
Łańcuch: I_04_16 ⇒ I_04_17  [dokładnie] -/
theorem W_I_04_17 : type_of% @Czesc1.I_04_17 := by
  obtain ⟨hn1, hn2, hprod, hsq⟩ := Czesc1.I_04_16
  have inj := GaussianInt.toComplex_injective
  have e1 : GaussianInt.toComplex ⟨2, 1⟩ = 2 + Complex.I := by
    rw [GaussianInt.toComplex_def]; push_cast; ring
  have e2 : GaussianInt.toComplex ⟨2, -1⟩ = 2 - Complex.I := by
    rw [GaussianInt.toComplex_def]; push_cast; ring
  have hmul : (⟨2, 1⟩ : GaussianInt) * ⟨2, -1⟩ = 5 := by
    apply inj
    rw [map_mul, e1, e2, hprod]; exact (map_ofNat _ 5).symm
  -- norma kratki = kwadrat długości w ℂ
  have hnorm : ∀ (x : GaussianInt) (z : ℂ), GaussianInt.toComplex x = z → ‖z‖ = Real.sqrt 5 →
      x.norm = 5 := by
    intro x z hx hz
    have h := GaussianInt.intCast_real_norm x
    rw [hx, Complex.normSq_eq_norm_sq, hz, Real.sq_sqrt (by norm_num)] at h
    exact_mod_cast h
  have nu : ∀ x : GaussianInt, x.norm = 5 → ¬ IsUnit x := by
    intro x hx hu
    rw [← Zsqrtd.norm_eq_one_iff' (by norm_num)] at hu
    omega
  have u1 := nu _ (hnorm _ _ e1 hn1)
  have u2 := nu _ (hnorm _ _ e2 hn2)
  refine ⟨hmul, u1, u2, Nat.prime_five, ?_⟩
  intro hp
  have h5 : ((5 : ℕ) : GaussianInt) = 5 := by norm_num
  rw [h5, ← hmul] at hp
  rcases hp.irreducible.isUnit_or_isUnit rfl with h | h
  · exact u1 h
  · exact u2 h

/-- **I-04.22 z reguły pękania I-04.20 i z I-03.6** (most rozdz. 3 → rozdz. 4): pięć jest
nierozkładalne na okręgu, bo jest pierwsze (I-03.6), a pęka na kratce, bo daje resztę 1 przy
dzieleniu przez 4 (I-04.20).
Łańcuch: I_04_20 ⇒ I_04_22  [dokładnie] -/
theorem W_I_04_22 : type_of% @Czesc1.I_04_22 :=
  ⟨(Czesc1.I_03_6 5 (by norm_num)).2 Nat.prime_five,
    (Czesc1.I_04_20.1 5 Nat.prime_five (by norm_num)).2⟩

/-! ## Część III -/

/-- Każde przedstawienie `a² + b² = N` leży w pudełku, które przegląda `r2`, więc `r2 N > 0`. -/
theorem r2_pos_of_rep {a b : ℤ} {N : ℕ} (h : a ^ 2 + b ^ 2 = N) : 0 < Czesc3.r2 N := by
  unfold Czesc3.r2
  apply Finset.card_pos.mpr
  refine ⟨(a, b), ?_⟩
  have hb : ∀ c : ℤ, c ^ 2 ≤ N → -(Nat.sqrt N : ℤ) ≤ c ∧ c ≤ Nat.sqrt N := by
    intro c hc
    have hc' : c.natAbs ^ 2 ≤ N := by
      have : ((c.natAbs ^ 2 : ℕ) : ℤ) ≤ N := by push_cast; rw [sq_abs]; exact hc
      exact_mod_cast this
    have hs : c.natAbs ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hc'
    have : |c| ≤ (Nat.sqrt N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hs
    exact abs_le.mp this
  have ha := hb a (by nlinarith [sq_nonneg b])
  have hb' := hb b (by nlinarith [sq_nonneg a])
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ha, Finset.mem_Icc.mpr hb'⟩, h⟩

/-- **III-09.4 z III-09.3**: energii 3 nie ma żadne drganie (`r₂(3) = 0`, III-09.3), więc trójki
nie da się zapisać jako sumy dwóch kwadratów.
Łańcuch: III_09_3 ⇒ III_09_4  [dokładnie] -/
theorem W_III_09_4 : type_of% @Czesc3.III_09_4 := by
  intro a b h
  have h0 := Czesc3.III_09_3.2.2.1
  have := r2_pos_of_rep (N := 3) (by exact_mod_cast h)
  omega

/-- **III-09.20 z reguły III-09.21** („nie pękają, bo ich pierścienie są puste”): `r₂(p) = 0`,
więc `p` nie jest sumą dwóch kwadratów, więc (III-09.21) zostaje pierwsza na kratce Gaussa.
Łańcuch: III_09_21 ⇒ III_09_20  [odwrotnie] -/
theorem W_III_09_20 : type_of% @Czesc3.III_09_20 := by
  have puste : (Czesc3.r2 3 = 0 ∧ Czesc3.r2 7 = 0 ∧ Czesc3.r2 11 = 0 ∧ Czesc3.r2 19 = 0) := by
    decide +kernel
  have z : ∀ p : ℕ, p.Prime → Czesc3.r2 p = 0 → Prime (p : GaussianInt) := by
    intro p hp hr
    have : Fact p.Prime := ⟨hp⟩
    by_contra hnp
    obtain ⟨a, b, hab⟩ := (Czesc3.III_09_21 p).1.1 hnp
    have := r2_pos_of_rep (a := a) (b := b) (N := p) (by exact_mod_cast hab)
    omega
  exact ⟨puste, z 3 (by norm_num) puste.1, z 7 (by norm_num) puste.2.1,
    z 11 (by norm_num) puste.2.2.1, z 19 (by norm_num) puste.2.2.2⟩

/-- **III-09.16 z III-09.15 i III-09.17**: punkt `(2, 1)` leży na okręgu energii 5 (III-09.15),
a punkt kratki na okręgu `N` to rozkład `N = (a + bi)(a − bi)` (III-09.17).
Łańcuch: III_09_15 ⇒ III_09_16  [dokładnie]; III_09_17 ⇒ III_09_16  [odwrotnie] -/
theorem W_III_09_16 : type_of% @Czesc3.III_09_16 := by
  refine ⟨?_, ?_⟩
  · have h := (Czesc3.III_09_17 2 1 5).2 (by exact_mod_cast Czesc3.III_09_15)
    have hs : star (⟨2, 1⟩ : GaussianInt) = ⟨2, -1⟩ := rfl
    rw [hs] at h
    exact_mod_cast h
  · have h := GaussianInt.intCast_real_norm (⟨2, 1⟩ : GaussianInt)
    have e1 : GaussianInt.toComplex ⟨2, 1⟩ = 2 + Complex.I := by
      rw [GaussianInt.toComplex_def]; push_cast; ring
    rw [e1] at h
    rw [← h]
    norm_num [Zsqrtd.norm_def]

/-- `χ₄` zależy tylko od reszty z dzielenia przez 4. -/
theorem chi4_mod (n : ℕ) : ZMod.χ₄ (n : ZMod 4) = ZMod.χ₄ ((n % 4 : ℕ) : ZMod 4) := by
  rw [ZMod.natCast_mod]

/-- **III-09.23 z III-09.22 i reguły pękania III-09.21** („Liczba 5 daje resztę 1, więc dostaje
plus i pęka”): wartości `χ₄` na resztach 1 i 3 (III-09.22) i reguła pękania (III-09.21).
Łańcuch: III_09_22 ⇒ III_09_23  [dokładnie] -/
theorem W_III_09_23 : type_of% @Czesc3.III_09_23 := by
  intro p _ hodd
  obtain ⟨⟨v1, -, v3, -⟩, -⟩ := Czesc3.III_09_22
  have reg := (Czesc3.III_09_21 p).2.2 hodd
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rw [chi4_mod p]
  rcases h13 with h | h
  · rw [h, v1]
    have hnp : ¬ Prime (p : GaussianInt) := reg.2 h
    exact ⟨⟨fun _ => hnp, fun _ => rfl⟩, ⟨fun e => absurd e (by decide), fun hp => absurd hp hnp⟩⟩
  · rw [h, v3]
    have hp : Prime (p : GaussianInt) := by
      by_contra hnp; have := reg.1 hnp; omega
    exact ⟨⟨fun e => absurd e (by decide), fun hnp => absurd hp hnp⟩, ⟨fun _ => hp, fun _ => rfl⟩⟩

/-- **III-09.28 z III-09.27 i z ćwierćobrotu I-04.3** (most rozdz. 4 → rozdz. 9): dwójka w zegarze
mod 5 i ćwierćobrót `i` mają ten sam okres 4 (III-09.27, I-04.3), więc przepis `2ᵏ ↦ iᵏ` jest
dobrze określony (M3) i zamienia mnożenie reszt w składanie ćwierćobrotów.
Łańcuch: III_09_27 ⇒ III_09_28  [dokładnie] -/
theorem W_III_09_28 : type_of% @Czesc3.III_09_28 := by
  obtain ⟨⟨p1, p2, p3, -⟩, o2⟩ := Czesc3.III_09_27
  obtain ⟨-, i2, i3, -, oI⟩ := Czesc1.I_04_3
  -- dla wykładników 0..3 przepis wprost z tabeli potęg
  have small : ∀ r < 4, Czesc3.chi5 ((2 : ZMod 5) ^ r) = Complex.I ^ r := by
    intro r hr
    interval_cases r
    · simp [Czesc3.chi5]
    · rw [p1, pow_one]; rfl
    · rw [p2, i2]; rfl
    · rw [p3, i3]; rfl
  have h2k : ∀ k : ℕ, Czesc3.chi5 ((2 : ZMod 5) ^ k) = Complex.I ^ k := by
    intro k
    have e1 : (2 : ZMod 5) ^ k = (2 : ZMod 5) ^ (k % 4) := by rw [← o2, pow_mod_orderOf]
    have fin2 : IsOfFinOrder (2 : ZMod 5) := orderOf_pos_iff.mp (by rw [o2]; norm_num)
    have e2 : Complex.I ^ k = Complex.I ^ (k % 4) :=
      M3_ten_sam_okres (2 : ZMod 5) Complex.I fin2 (by rw [o2, oI]) e1
    rw [e1, e2]
    exact small _ (Nat.mod_lt _ (by norm_num))
  have gen' : ∀ a : ZMod 5, a ≠ 0 → ∃ k ∈ Finset.range 4, a = 2 ^ k := by decide
  have gen : ∀ a : ZMod 5, a ≠ 0 → ∃ k, a = 2 ^ k := by
    intro a ha
    obtain ⟨k, -, hk⟩ := gen' a ha
    exact ⟨k, hk⟩
  have c0 : Czesc3.chi5 0 = 0 := rfl
  refine ⟨fun a b => ?_, by simpa using h2k 0, h2k⟩
  by_cases ha : a = 0
  · rw [ha, zero_mul, c0, zero_mul]
  by_cases hb : b = 0
  · rw [hb, mul_zero, c0, mul_zero]
  obtain ⟨j, rfl⟩ := gen a ha
  obtain ⟨k, rfl⟩ := gen b hb
  rw [← pow_add, h2k, h2k, h2k, pow_add]

/-- **III-09.33 z III-09.34, III-09.35 i III-09.36** (reguła 8(N + 1) z Jacobiego): liczba punktów
to `8·σ*(N)` (III-09.34), dla pierwszej `σ* = N + 1` (III-09.35), a `σ* = N + 1` przy `4 ∤ N`
wymusza pierwszość (III-09.36); wielokrotności czwórki do 15 sprawdzone wprost.
Łańcuch: III_09_36 ⇒ III_09_33  [dokładnie]; III_09_34 ⇒ III_09_33  [odwrotnie]; III_09_35 ⇒ III_09_33  [dokładnie] -/
theorem W_III_09_33 : type_of% @Czesc3.III_09_33 := by
  intro N hN
  have hJ := Czesc3.III_09_34 N hN
  have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
  have hN15 : N ≤ 15 := (Finset.mem_Icc.mp hN).2
  rw [hJ]
  constructor
  · intro h
    have hs : Czesc3.sigmaStar N = N + 1 := by omega
    by_cases h4 : 4 ∣ N
    · exfalso
      obtain ⟨c, rfl⟩ := h4
      have : c ≤ 3 := by omega
      interval_cases c <;> revert hs <;> decide
    · exact Czesc3.III_09_36 N hN1 h4 hs
  · intro hp
    rw [Czesc3.III_09_35 N hp]

/-- **III-09.35 w pełnym brzmieniu z III-09.34** („Liczba pierwsza ma tylko dwa dzielniki, 1 i
siebie, więc wychodzi 8(N + 1)”): dla pierwszej `p ≤ 15` liczba punktów `r₄(p) = 8(p + 1)`.
Łańcuch: III_09_34 ⇒ III_09_35  [pełne zdanie] -/
theorem W_III_09_35_pelne (p : ℕ) (hp : p.Prime) (h15 : p ≤ 15) : Czesc3.r4 p = 8 * (p + 1) := by
  rw [Czesc3.III_09_34 p (Finset.mem_Icc.mpr ⟨hp.one_lt.le, h15⟩), Czesc3.III_09_35 p hp]

/-- **III-10.9 z III-10.8 i III-10.7**: punkt stały odbicia `s ↦ 1 − s` jest rzeczywisty
(III-10.7: tam `1 − s` to lustro), więc leży na prostej punktów stałych lustra `Re s = ½`
(III-10.8): zostaje tylko `s = ½`.
Łańcuch: III_10_8 ⇒ III_10_9  [dokładnie] -/
theorem W_III_10_9 : type_of% @Czesc3.III_10_9 := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have him : s.im = 0 := by
      have := congrArg Complex.im h
      simp at this; linarith
    have hl : Czesc3.lustro s = s := by
      rw [← (Czesc3.III_10_7.2.1 s).2 him, h]
    have hre : s.re = 1 / 2 := by
      have : s ∈ {s : ℂ | Czesc3.lustro s = s} := hl
      rw [Czesc3.III_10_8] at this
      exact this
    apply Complex.ext <;> simp [hre, him]
  · rintro rfl; ring

/-- **III-11.12 w pełnym brzmieniu z III-11.8** („Jedna z tych fal rosłaby szybciej niż √x”):
zero poza prostą ma odbite zero (III-11.12), jedno z nich ma część rzeczywistą `> ½`, a fala
zera `ρ` ma wysokość `x^{Re ρ}` (III-11.8), czyli rośnie szybciej niż `√x = x^{1/2}`.
Łańcuch: III_11_8 ⇒ III_11_12  [pełne zdanie] -/
theorem W_III_11_12_fala (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0)
    (hs : s.re ≠ 1 / 2) :
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ∀ x : ℝ, 1 < x → Real.sqrt x < ‖(x : ℂ) ^ ρ‖ := by
  obtain ⟨hl, -, hmax⟩ := Czesc3.III_11_12 s h0 h1 hz
  have hm := hmax hs
  have fala : ∀ ρ : ℂ, ρ ≠ 0 → 1 / 2 < ρ.re → ∀ x : ℝ, 1 < x → Real.sqrt x < ‖(x : ℂ) ^ ρ‖ := by
    intro ρ hρ hre x hx
    have h8 := (Czesc3.III_11_8 x (by linarith) ρ).1
    have hn : ‖(x : ℂ) ^ ρ‖ = x ^ ρ.re := by
      have hρn : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hρ
      rw [norm_div] at h8
      field_simp at h8
      linarith [h8]
    rw [hn, Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hx hre
  rcases lt_max_iff.mp hm with h | h
  · refine ⟨s, hz, fala s ?_ h⟩
    intro e; rw [e] at h0; simp at h0
  · refine ⟨Czesc3.lustro s, hl, fala _ ?_ h⟩
    intro e; rw [e] at h; simp at h; linarith

/-! ## Część II -/

/-- **II-06.24 z jednoznacznego rozkładu III-09.12** (most rozdz. 6 → rozdz. 9; zdanie książki:
„wynika wprost z tego, że każdą liczbę rozkłada się na czynniki pierwsze tylko w jeden sposób”):
wspólny powrót rytmów `log p` i `log q` dałby `pⁿ = qᵐ`, czyli dwa różne rozkłady jednej liczby.
Łańcuch: III_09_12 ⇒ II_06_24  [dokładnie] -/
theorem W_II_06_24 : type_of% @Czesc2.II_06_24 := by
  intro p q hp hq hpq t ht
  rintro ⟨m, n, hm, hn⟩
  have lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have lq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hm0 : (0 : ℝ) < m := by rw [← hm]; positivity
  have hn0 : (0 : ℝ) < n := by rw [← hn]; positivity
  have hm0' : 0 < m := by exact_mod_cast hm0
  have hn0' : 0 < n := by exact_mod_cast hn0
  -- n·log p = m·log q
  have hrel : (n.toNat : ℝ) * Real.log p = (m.toNat : ℝ) * Real.log q := by
    have e1 : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0'.le
    have e2 : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0'.le
    rw [e1, e2, ← hm, ← hn]; ring
  have hpow : p ^ n.toNat = q ^ m.toNat := by
    have : Real.log ((p : ℝ) ^ n.toNat) = Real.log ((q : ℝ) ^ m.toNat) := by
      rw [Real.log_pow, Real.log_pow, hrel]
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos (by exact_mod_cast hp.pos) _))
      (Set.mem_Ioi.mpr (pow_pos (by exact_mod_cast hq.pos) _)) this
    exact_mod_cast this
  have hN : 1 < p ^ n.toNat := Nat.one_lt_pow (by omega) hp.one_lt
  have hperm := (Czesc3.III_09_12 (p ^ n.toNat) hN).2 (List.replicate n.toNat p)
    (List.replicate m.toNat q)
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hp) (by simp)
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hq) (by simp [hpow])
  have hmem : p ∈ List.replicate m.toNat q :=
    hperm.subset (List.mem_replicate.mpr ⟨by omega, rfl⟩)
  exact hpq (List.eq_of_mem_replicate hmem)

/-- **II-06.18 w pełnym brzmieniu z II-06.17** („Przy różnicy równej pół obrotu prawo ma ostre
załamanie”): prawo energii po ukryciu wskazówki to `2 − 2|cos(π·d)|` (II-06.17, `d` w obrotach),
a ta funkcja nie ma pochodnej w `d = ½` (II-06.18, naprawa).
Łańcuch: II_06_17 ⇒ II_06_18_naprawa  [pełne zdanie] -/
theorem W_II_06_18_zalamanie :
    (∀ x z : ℝ, IsLeast (Set.range fun y => Czesc2.Esp x y z)
      (2 - 2 * |Real.cos (Real.pi * (x - z))|)) ∧
    ¬ DifferentiableAt ℝ (fun d : ℝ => 2 - 2 * |Real.cos (Real.pi * d)|) (1 / 2) := by
  refine ⟨fun x z => ?_, ?_⟩
  · obtain ⟨hlow, hpos, hneg⟩ := Czesc2.II_06_17 x z
    refine ⟨?_, ?_⟩
    · by_cases hc : 0 ≤ Real.cos (Real.pi * (x - z))
      · exact ⟨_, hpos hc⟩
      · exact ⟨_, hneg (not_le.mp hc)⟩
    · rintro _ ⟨y, rfl⟩; exact hlow y
  · intro hd
    apply Naprawy.II_06_18_naprawa
    have : (fun d : ℝ => |Real.cos (Real.pi * d)|) =
        fun d => (2 - (2 - 2 * |Real.cos (Real.pi * d)|)) / 2 := by
      funext d; ring
    rw [this]
    exact ((differentiableAt_const _).sub hd).div_const _

/-- **II-08.5 z II-08.4**: wszystkich par (osiem rzutów, dziewiąty) jest `2⁹` (II-08.4), a każdy
ciąg ośmiu rzutów ma dwie kontynuacje, więc ciągów ośmiu rzutów jest `2⁸ = 256`.
Łańcuch: II_08_4 ⇒ II_08_5  [dokładnie] -/
theorem W_II_08_5 : type_of% @Czesc2.II_08_5 := by
  have h := (Czesc2.II_08_4 (fun _ => true)).2
  rw [Fintype.card_prod, Fintype.card_bool] at h
  refine ⟨by omega, rfl⟩

/-! ## Powtórzenia: jedno twierdzenie, odesłania -/

/-- **Reguła pękania z dodatku A (A-6, Lean `A_7`) jako odesłanie do III-09.21.**
Łańcuch: III_09_21 ⇒ A_7  [odesłanie] -/
theorem W_A_7 : type_of% @EpilogDodatki.A_7 := by
  intro p _
  obtain ⟨h1, h2, -⟩ := Czesc3.III_09_21 p
  refine ⟨?_, fun h => h2.2 h⟩
  constructor
  · intro hp
    by_contra h3
    exact (h1.2 (h2.2 h3)) hp
  · intro h3
    by_contra hnp
    exact (h2.1 (h1.1 hnp)) h3

/-! ## Rodzina matek: dalsze przejścia wyprowadzone z M1 i M4 -/

/-- **M1 dla dowolnej długości obiegu** (pełny obrót `p`, np. `2π` dla kątów `Real.Angle`). -/
theorem M1_powrot_ulamka_okres {p : ℝ} [Fact (0 < p)] {m : ℤ} {q : ℕ} (hq : 0 < q)
    (h : m.natAbs.gcd q = 1) (n : ℕ) :
    n • (((m : ℝ) / q * p : ℝ) : AddCircle p) = 0 ↔ q ∣ n := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, AddCircle.addOrderOf_div_of_gcd_eq_one' hq h]

/-- **II-07.3 z matki M1** (podwajanie): start `k/2ᵉ` (k nieparzyste) wraca do zera dokładnie po
`e` podwojeniach, bo mianownik nieskracalnego ułamka to `2ᵉ`.
Łańcuch: M1_powrot_ulamka ⇒ II_07_3  [odesłanie] -/
theorem W_II_07_3 : type_of% @Czesc2.II_07_3 := by
  intro k e hk
  have hg : k.natAbs.gcd (2 ^ e) = 1 := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact Int.natAbs_odd.mpr hk
  have M := fun n => M1_powrot_ulamka (m := k) (q := 2 ^ e) (by positivity) hg n
  push_cast at M
  refine ⟨(M _).2 dvd_rfl, fun j hj h => ?_⟩
  have h2 := (M _).1 h
  have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h2
  omega

/-- **V-17.9 z matki M1** (cztery ćwierćobroty pętli to pełny obrót): ćwierć obrotu `π/2` ma okres
powrotu 4, więc nawinięcie `n + 4` i `n` dają ten sam kąt i ten sam odczyt.
Łańcuch: M1_powrot_ulamka_okres ⇒ V_17_9  [odesłanie] -/
theorem W_V_17_9 : type_of% @Czesc5.V_17_9 := by
  intro g n
  haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h4 : (4 : ℕ) • ((((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0 :=
    (M1_powrot_ulamka_okres (p := 2 * Real.pi) (m := 1) (q := 4) (by norm_num) (by norm_num) 4).2 dvd_rfl
  have e : ((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) * (2 * Real.pi) = Real.pi / 2 := by push_cast; ring
  rw [e] at h4
  have h4' : (4 : ℕ) • ((Real.pi / 2 : ℝ) : Real.Angle) = 0 := h4
  have key : ((((n + 4 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) =
      (((n : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
    rw [show (((n + 4 : ℕ) : ℝ) * (Real.pi / 2)) = (n : ℝ) * (Real.pi / 2) + (4 : ℕ) • (Real.pi / 2) by
      push_cast; ring, Real.Angle.coe_add, Real.Angle.coe_nsmul, h4', add_zero]
  exact ⟨key, by rw [key]⟩

/-- **Okres ćwierćobrotu `i` z matki M4** (rozdz. 4): `i² = −1`, więc okres 4.
Łańcuch: M4_cwiercobrot ⇒ I_04_3  [część] -/
theorem W_I_04_3_okres : orderOf Complex.I = 4 :=
  M4_cwiercobrot Complex.I (by norm_num) Complex.I_sq

/-- **Okres dwójki w zegarze mod 5 z matki M4** (rozdz. 9): `2² = 4 = −1`, więc okres 4 — ta sama
matka co dla `i`.
Łańcuch: M4_cwiercobrot ⇒ III_09_27  [część] -/
theorem W_III_09_27_okres : orderOf (2 : ZMod 5) = 4 :=
  M4_cwiercobrot (2 : ZMod 5) (by decide) (by decide)

/-! ## Powtórzenia (ciąg dalszy) -/

/-- **E-2 jako odesłanie do I-04.17** (5 = (2 + i)(2 − i), czynniki nieodwracalne).
Łańcuch: I_04_17 ⇒ E_2  [odesłanie] -/
theorem W_E_2 : type_of% @EpilogDodatki.E_2 :=
  ⟨Czesc1.I_04_17.2.2.2.1, Czesc1.I_04_17.1, Czesc1.I_04_17.2.1, Czesc1.I_04_17.2.2.1⟩

/-- **Reguła pękania z I-04.20 jako odesłanie do III-09.21** (dwie pierwsze części I-04.20).
Łańcuch: III_09_21 ⇒ I_04_20  [część] -/
theorem W_I_04_20_regula :
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ∧ ¬ Prime ((p : ℕ) : GaussianInt)) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 → Prime ((p : ℕ) : GaussianInt)) := by
  refine ⟨fun p hp h1 => ?_, fun p hp h3 => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨h1', h2', -⟩ := Czesc3.III_09_21 p
    have hs := h2'.2 (by omega)
    exact ⟨hs, h1'.2 hs⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨h1', h2', -⟩ := Czesc3.III_09_21 p
    by_contra hn
    exact (h2'.1 (h1'.1 hn)) (by omega)

/-- **σ*(N) = N + 1 ⇔ N pierwsza (dla 4 ∤ N)**: oba kierunki z rozdz. 9 w jednym zdaniu.
Łańcuch: III_09_35 ⇒ III_09_36  [zszycie] -/
theorem W_III_09_35_36 (N : ℕ) (hN : 1 ≤ N) (h4 : ¬ 4 ∣ N) :
    Czesc3.sigmaStar N = N + 1 ↔ N.Prime :=
  ⟨Czesc3.III_09_36 N hN h4, Czesc3.III_09_35 N⟩

/-- **D-B.31b jako odesłanie do III-09.35/36** (ta sama równoważność, osobny dowód w pętli).
Łańcuch: III_09_36 ⇒ DB_31b_petla  [odesłanie] -/
theorem W_DB_31b : type_of% @Petla.P7.DB_31b_petla := by
  intro N h4
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact absurd (dvd_zero 4) h4
  · exact W_III_09_35_36 N hN h4

/-- **III-09.37 i RC-3 w pełnym brzmieniu z III-09.36** („Haczyk kryje się tylko w
wielokrotnościach czwórki, ale tam kontrprzykład musiałby mieć ponad sześćdziesiąt cyfr”):
poza wielokrotnościami czwórki `σ* = N + 1` wymusza pierwszość (III-09.36), a w nich każdy
taki `N` jest podzielny przez 8 i większy niż `10⁶⁰` (III-09.37, pętla).
Łańcuch: III_09_36 ⇒ III_09_37_petla; III_09_37_petla ⇒ RC_3a_petla  [pełne zdanie] -/
theorem W_III_09_37_pelne (N : ℕ) (hN : 1 ≤ N) (h : Czesc3.sigmaStar N = N + 1) :
    N.Prime ∨ (8 ∣ N ∧ 10 ^ 60 < N) := by
  by_cases h4 : 4 ∣ N
  · right
    have := III_09_37_petla N hN h4 h
    exact ⟨this.1, this.2.2.2.2.2⟩
  · left
    exact Czesc3.III_09_36 N hN h4 h

/-! ## Część IV -/

/-- **IV-R.2 (część a) jako odesłanie do IV-13.4**: dopóki rozrzut energii razy czas do kwadratu
jest mniejszy niż 2, amplituda powrotu nie znika — to kontrapozycja IV-13.4 (pętla, P3).
Łańcuch: IV_13_4a_petla ⇒ IV_R_2_petla  [część] -/
theorem W_IV_R_2a : ∀ {n : ℕ} (p E : Fin n → ℝ), (∀ k, 0 ≤ p k) → ∑ k, p k = 1 → ∀ t : ℝ,
    (∑ k, p k * (E k - ∑ j, p j * E j) ^ 2) * t ^ 2 < 2 → Petla.P4.ampl p E t ≠ 0 := by
  intro n p E hp h1 t h hz
  have := P3.IV_13_4a_petla p E hp h1 t hz
  rw [mul_comm] at h
  linarith

/-- **IV-R.3 (równanie sine-Gordona dla oddychającego wzorca) jako odesłanie do IV-13.12b**:
to samo równanie, udowodnione w pętli dwa razy (P3 i P4).
Łańcuch: IV_13_12b_petla ⇒ IV_R_3_petla  [część] -/
theorem W_IV_R_3_SG (ω : ℝ) (hω : 0 < ω) (hω1 : ω < 1) (x t : ℝ) :
    deriv (fun t => deriv (fun t => Czesc4.oddech ω x t) t) t -
      deriv (fun x => deriv (fun x => Czesc4.oddech ω x t) x) x + Real.sin (Czesc4.oddech ω x t) = 0 := by
  have h := P3.IV_13_12b_petla ω hω hω1 x t
  unfold P3.sgOp at h
  rw [one_mul] at h
  exact h

/-- **IV-13.16 w pełnym brzmieniu z IV-13.15** („zmienią jedynie podziałkę, a wszystkie wzajemne
relacje zostaną”): przy sztywności `K` każdy okres dzieli się przez `√K` (IV-13.15, pętla), a
stosunek dwóch okresów się nie zmienia, bo wspólny czynnik się skraca (IV-13.1b).
Łańcuch: IV_13_15_petla ⇒ IV_13_1b  [pełne zdanie] -/
theorem W_IV_13_16_pelne (K : ℝ) (hK : 0 < K) (φ₁ φ₂ : ℝ → ℝ → ℝ) (T₁ T₂ : ℝ)
    (h₁ : ∀ x t, φ₁ x (t + T₁) = φ₁ x t) (h₂ : ∀ x t, φ₂ x (t + T₂) = φ₂ x t) :
    (∀ x t, φ₁ (√K * x) (√K * (t + T₁ / √K)) = φ₁ (√K * x) (√K * t)) ∧
    (∀ x t, φ₂ (√K * x) (√K * (t + T₂ / √K)) = φ₂ (√K * x) (√K * t)) ∧
    (T₂ / √K) / (T₁ / √K) = T₂ / T₁ := by
  have hs : (√K)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hK).ne'
  refine ⟨(P3.IV_13_15_petla K hK).2.2 φ₁ T₁ h₁, (P3.IV_13_15_petla K hK).2.2 φ₂ T₂ h₂, ?_⟩
  have := Czesc4.IV_13_1b T₁ T₂ (√K)⁻¹ hs
  rw [div_eq_mul_inv T₂, div_eq_mul_inv T₁, mul_comm T₂, mul_comm T₁]
  exact this

/-- **IV-13.6 w pełnym brzmieniu z IV-13.5** („przy blokadzie 3:1 ten stosunek jest stały jak w
przekładni”): blokada daje tempo czasu `3v` przy tempie przestrzeni `v` (IV-13.6), a stosunek
liczników obiegów to stosunek temp (IV-13.5), czyli 3.
Łańcuch: IV_13_5 ⇒ IV_13_6  [pełne zdanie] -/
theorem W_IV_13_6_przekladnia {θt θs : ℝ → ℝ} {C v t T : ℝ} (h : ∀ t, θt t - 3 * θs t = C)
    (hs : HasDerivAt θs v t) (hv : v ≠ 0) (hT : T ≠ 0) :
    HasDerivAt θt (3 * v) t ∧ ((3 * v) * T / (2 * Real.pi)) / (v * T / (2 * Real.pi)) = 3 := by
  refine ⟨Czesc4.IV_13_6 h hs, ?_⟩
  rw [(Czesc4.IV_13_5 v (3 * v) T hv hT).1]
  field_simp

/-- **Bell jako 75 % (IV-14.6 + IV-14.8)**: jeśli korelacje `E = 2p − 1` gry pochodzą z modelu
z ukrytym stanem niezależnym od ustawień, to częstość wygranych `½ + S/8` (IV-14.6) nie
przekracza `¾`, bo `|S| ≤ 2` (IV-14.8). To łączy 75 % z rozdz. 14 (IV-14.2) z granicą Bella.
Łańcuch: IV_14_6 ⇒ IV_14_8  [zszycie] -/
theorem W_IV_14_75 {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (A0 A1 B0 B1 : Ω → ℝ) (hA0 : ∀ ω, |A0 ω| ≤ 1)
    (hA1 : ∀ ω, |A1 ω| ≤ 1) (hB0 : ∀ ω, |B0 ω| ≤ 1) (hB1 : ∀ ω, |B1 ω| ≤ 1)
    (p00 p01 p10 p11 : ℝ)
    (hE : (2 * p00 - 1) + (2 * p01 - 1) + (2 * p10 - 1) - (2 * p11 - 1) =
      ∫ ω, (A0 ω * B0 ω + A0 ω * B1 ω + A1 ω * B0 ω - A1 ω * B1 ω) ∂μ) :
    (p00 + p01 + p10 + (1 - p11)) / 4 ≤ 3 / 4 := by
  rw [Czesc4.IV_14_6, hE]
  have := (abs_le.mp (Czesc4.IV_14_8 μ A0 A1 B0 B1 hA0 hA1 hB0 hB1)).2
  linarith

/-! ## Część III (ciąg dalszy) -/

/-- **III-12.9 z III-12.8** (zabawka F): w zerze `e^{4z} + e^{−4z} = −3`, a długości obu strzałek
muszą być różne — gdyby były równe, `z` leżałoby na osi urojonej, a tam `F = 3 + 2cos ≥ 1`
(III-12.8), więc nie ma zera.
Łańcuch: III_12_8 ⇒ III_12_9  [dokładnie] -/
theorem W_III_12_9 : type_of% @Czesc3.III_12_9 := by
  intro z hz
  have hsum : Complex.exp (4 * z) + Complex.exp (-(4 * z)) = -3 := by
    unfold Czesc3.F at hz; linear_combination hz
  refine ⟨hsum, fun hn => ?_⟩
  rw [Complex.norm_exp, Complex.norm_exp] at hn
  have hre : z.re = 0 := by
    have h := Real.exp_injective hn
    simp only [Complex.neg_re, Complex.mul_re] at h
    norm_num at h
    linarith
  have hz' : z = ((z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  obtain ⟨e, h1⟩ := Czesc3.III_12_8 z.im
  rw [← hz'] at e
  rw [e] at hz
  have : (3 + 2 * Real.cos (4 * z.im) : ℝ) = 0 := by exact_mod_cast hz
  linarith

/-! ## Dalsze łańcuchy części I i IV -/

/-- **I-04.19 z reguły I-04.20** (przykłady z reguły pękania): 3 i 7 dają resztę 3 przy dzieleniu
przez 4, więc zostają pierwsze na kratce; 13, 17 i 29 dają resztę 1, więc pękają.
Łańcuch: I_04_20 ⇒ I_04_19  [odwrotnie] -/
theorem W_I_04_19 : type_of% @Czesc1.I_04_19 := by
  obtain ⟨r1, r3, -⟩ := Czesc1.I_04_20
  refine ⟨by decide, ?_, r3 3 (by norm_num) (by norm_num), r3 7 (by norm_num) (by norm_num),
    by decide, (r1 13 (by norm_num) (by norm_num)).2, (r1 17 (by norm_num) (by norm_num)).2,
    (r1 29 (by norm_num) (by norm_num)).2⟩
  intro α β h hα hβ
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

/-- **75 % to dokładnie najlepszy gotowy plan** (IV-14.1 + IV-14.2a): plan „zawsze plus” wygrywa
3 z 4 par (IV-14.1), a żaden plan nie wygrywa więcej (IV-14.2a).
Łańcuch: IV_14_1 ⇒ IV_14_2a  [zszycie] -/
theorem W_IV_14_2_najlepszy :
    IsGreatest (Set.range fun f : (Bool → Bool) × (Bool → Bool) => Czesc4.ileWygranych f.1 f.2) 3 :=
  ⟨⟨(fun _ => true, fun _ => true), Czesc4.IV_14_1⟩,
    by rintro _ ⟨f, rfl⟩; exact Czesc4.IV_14_2a f.1 f.2⟩

/-- **V-16.2 z matki M1** (frustracja trzech wskazówek): pół obrotu ma okres powrotu 2, więc
`π + π = 0`, a samo `π ≠ 0`; trzecia wskazówka nie stanie naprzeciw dwóch, które stoją
naprzeciw siebie nawzajem — nieparzysta pętla dokłada pół obrotu.
Łańcuch: M1_powrot_ulamka_okres ⇒ V_16_2  [odesłanie] -/
theorem W_V_16_2 : type_of% @Czesc5.V_16_2 := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hpi : ((Real.pi : ℝ) : Real.Angle) ≠ 0 := by
    have h := M1_powrot_ulamka_okres (p := 2 * Real.pi) (m := 1) (q := 2) (by norm_num) (by norm_num) 1
    have e : ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * (2 * Real.pi) = Real.pi := by push_cast; ring
    rw [e, one_nsmul] at h
    intro h0
    have := h.1 h0
    omega
  rintro ⟨a, b, c, h1, h2, h3⟩
  rw [h1, h2] at h3
  apply hpi
  have : a + (Real.pi : Real.Angle) + 0 = a + (Real.pi : Real.Angle) + (Real.pi : Real.Angle) := by
    rw [add_zero]; exact h3
  exact (add_left_cancel this).symm


/-- **III-09.32 z reguły III-09.33** (przykład z reguły): 4, 6 i 9 nie są pierwsze, więc według
reguły 8(N + 1) ich liczba punktów musi się różnić od `8(N + 1)` — „równość się sypała”.
Łańcuch: III_09_33 ⇒ III_09_32  [odwrotnie] -/
theorem W_III_09_32 : type_of% @Czesc3.III_09_32 := by
  have v : Czesc3.r4 4 = 24 ∧ Czesc3.r4 6 = 96 ∧ Czesc3.r4 9 = 104 := by decide +kernel
  have nz : ∀ N, 1 ≤ N → N ≤ 15 → ¬ N.Prime → Czesc3.r4 N ≠ 8 * (N + 1) := fun N h1 h15 hp h =>
    hp ((Czesc3.III_09_33 N (Finset.mem_Icc.mpr ⟨h1, h15⟩)).1 h)
  exact ⟨v.1, v.2.1, v.2.2, nz 4 (by norm_num) (by norm_num) (by norm_num),
    nz 6 (by norm_num) (by norm_num) (by norm_num), nz 9 (by norm_num) (by norm_num) (by norm_num)⟩

/-- Potencjał sieci w zapisie laplasjanu (V-15.5) to potencjał sieci z przewodnościami 1 na
krawędziach (A-16). -/
theorem pot_iff_potW {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : V) (φ : V → ℝ) :
    Petla.P4.Pot G A B φ ↔
      Petla.P6.PotW (fun u v => if G.Adj u v then (1 : ℝ) else 0) A B φ := by
  unfold Petla.P4.Pot Petla.P6.PotW
  rw [funext_iff]
  refine forall_congr' fun u => ?_
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  have : ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * (φ u - φ v) =
      ∑ v ∈ G.neighborFinset u, (φ u - φ v) := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext v; simp
  rw [this]

/-- **V-15.5 jako odesłanie do A-16** (opór to odległość): wersja z przewodnościami (A-16, pętla)
z przewodnością 1 na każdej krawędzi daje wersję z rozdz. 15; dwa niezależne dowody tego samego.
Łańcuch: A_16_petla ⇒ V_15_5_petla  [odesłanie] -/
theorem W_V_15_5 : type_of% @Petla.P4.V_15_5_petla := by
  intro V _ _ G _ hG
  have hs : ∀ u v, (fun u v => if G.Adj u v then (1 : ℝ) else 0) u v =
      (fun u v => if G.Adj u v then (1 : ℝ) else 0) v u := fun u v => by simp [G.adj_comm]
  have h0 : ∀ u v, 0 ≤ (fun u v => if G.Adj u v then (1 : ℝ) else 0) u v := fun u v => by
    simp only; split_ifs <;> norm_num
  have hpos : ∀ u v, G.Adj u v → 0 < (fun u v => if G.Adj u v then (1 : ℝ) else 0) u v :=
    fun u v h => by simp [h]
  obtain ⟨-, -, h2, h3, h4⟩ := Petla.P6.A_16_petla G _ hs h0 hpos hG
  refine ⟨fun _ _ _ => sub_self _, fun A B φ hAB hφ => h2 A B φ hAB ((pot_iff_potW G A B φ).1 hφ),
    fun A B φ ψ hφ hψ => h3 A B φ ψ ((pot_iff_potW G A B φ).1 hφ) ((pot_iff_potW G B A ψ).1 hψ),
    fun A B C φ ψ χ hφ hψ hχ => h4 A B C φ ψ χ ((pot_iff_potW G A B φ).1 hφ)
      ((pot_iff_potW G B C ψ).1 hψ) ((pot_iff_potW G A C χ).1 hχ)⟩

end LekcjaModulo.Wnioski

/-! ## Audyt aksjomatów: dozwolone tylko `propext`, `Classical.choice`, `Quot.sound` -/

#print axioms LekcjaModulo.Wnioski.M0_najkrotszy_powrot
#print axioms LekcjaModulo.Wnioski.M1_powrot_ulamka
#print axioms LekcjaModulo.Wnioski.M2_okres_dzieli
#print axioms LekcjaModulo.Wnioski.M3_ten_sam_okres
#print axioms LekcjaModulo.Wnioski.M4_polobrot
#print axioms LekcjaModulo.Wnioski.M4_cwiercobrot
#print axioms LekcjaModulo.Wnioski.W_I_01_9
#print axioms LekcjaModulo.Wnioski.W_I_01_8
#print axioms LekcjaModulo.Wnioski.mem_powrotyZegara
#print axioms LekcjaModulo.Wnioski.W_I_01_2
#print axioms LekcjaModulo.Wnioski.W_I_02_13
#print axioms LekcjaModulo.Wnioski.W_I_02_15_pierwszy_intruz
#print axioms LekcjaModulo.Wnioski.W_I_02_22_trzy_kroki
#print axioms LekcjaModulo.Wnioski.W_I_03_6
#print axioms LekcjaModulo.Wnioski.M_pierwiastek_polobrotu
#print axioms LekcjaModulo.Wnioski.W_I_04_2
#print axioms LekcjaModulo.Wnioski.W_I_04_17
#print axioms LekcjaModulo.Wnioski.W_I_04_22
#print axioms LekcjaModulo.Wnioski.r2_pos_of_rep
#print axioms LekcjaModulo.Wnioski.W_III_09_4
#print axioms LekcjaModulo.Wnioski.W_III_09_20
#print axioms LekcjaModulo.Wnioski.W_III_09_16
#print axioms LekcjaModulo.Wnioski.chi4_mod
#print axioms LekcjaModulo.Wnioski.W_III_09_23
#print axioms LekcjaModulo.Wnioski.W_III_09_28
#print axioms LekcjaModulo.Wnioski.W_III_09_33
#print axioms LekcjaModulo.Wnioski.W_III_09_35_pelne
#print axioms LekcjaModulo.Wnioski.W_III_10_9
#print axioms LekcjaModulo.Wnioski.W_III_11_12_fala
#print axioms LekcjaModulo.Wnioski.W_II_06_24
#print axioms LekcjaModulo.Wnioski.W_II_06_18_zalamanie
#print axioms LekcjaModulo.Wnioski.W_II_08_5
#print axioms LekcjaModulo.Wnioski.W_A_7
#print axioms LekcjaModulo.Wnioski.M1_powrot_ulamka_okres
#print axioms LekcjaModulo.Wnioski.W_II_07_3
#print axioms LekcjaModulo.Wnioski.W_V_17_9
#print axioms LekcjaModulo.Wnioski.W_I_04_3_okres
#print axioms LekcjaModulo.Wnioski.W_III_09_27_okres
#print axioms LekcjaModulo.Wnioski.W_E_2
#print axioms LekcjaModulo.Wnioski.W_I_04_20_regula
#print axioms LekcjaModulo.Wnioski.W_III_09_35_36
#print axioms LekcjaModulo.Wnioski.W_DB_31b
#print axioms LekcjaModulo.Wnioski.W_III_09_37_pelne
#print axioms LekcjaModulo.Wnioski.W_IV_R_2a
#print axioms LekcjaModulo.Wnioski.W_IV_R_3_SG
#print axioms LekcjaModulo.Wnioski.W_IV_13_16_pelne
#print axioms LekcjaModulo.Wnioski.W_IV_13_6_przekladnia
#print axioms LekcjaModulo.Wnioski.W_IV_14_75
#print axioms LekcjaModulo.Wnioski.W_III_12_9
#print axioms LekcjaModulo.Wnioski.W_I_04_19
#print axioms LekcjaModulo.Wnioski.W_IV_14_2_najlepszy
#print axioms LekcjaModulo.Wnioski.W_V_16_2
#print axioms LekcjaModulo.Wnioski.W_III_09_32
#print axioms LekcjaModulo.Wnioski.pot_iff_potW
#print axioms LekcjaModulo.Wnioski.W_V_15_5
