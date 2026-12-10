/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import TorusPhysics.Spec
import TorusPhysics.Branch3_EmergentPhysics.EquatorSU2CoulombAndTwistors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Bidirectional Compaction & Double-Cover Core (`TorusPhysics/CompactionCore.lean`)

Zero custom structures/classes/inductives (`0 sorryAx`, standard axioms only).
Formalizes the bidirectional architecture uniting algebraic fiber derivatives, symplectic
`SU(2)` wedge invariance, and Diophantine radical compaction:
1. **Sztywność dwuliniowa (`canonicalWedge_rigidity`)**: każda antysymetryczna forma dwuliniowa
   z unormowaniem `Ω (1, 0) (0, 1) = 1` nad pierścieniem przemiennym równa jest wyznacznikowi
   `u.1 * v.2 - u.2 * v.1`.
2. **Zapadnięcie cienia całkowitoliczbowego (`flat_integer_shadow_collapse`)** vs
   **nietrywialne włókno wielomianowe (`polynomial_fiber_wedge_unit`)**.
3. **Realizacje zewnętrzne (`canonicalWedge_linear_map`, `canonicalWedge_su2_invariant`,
   `canonicalWedge_triad`)**: most do `zadanie43_su2_niezmienniczy_wybor_chi_jedna_osma` (`χ = ⅛`).
4. **Obalenie trójką Reyssata (`reyssat_refutes_polynomial_wedge_bound`)** oraz
   **dokładna równoważność dwukierunkowa (`arithmetic_wedge_iff_effective_abc`)**:
   `ArithmeticWedgePostulate p q K ↔ EffectiveAbc p q K` dla każdego `q > 0`.
-/

set_option autoImplicit false

namespace TorusPhysics.CompactionCore

open TorusPhysics.Spec

/-! ## 1. Bilinear Rigidity, Flat Integer Shadow & Polynomial Fiber -/

theorem canonicalWedge_rigidity (R : Type) [CommRing R] (Ω : (R × R) → (R × R) → R)
    (h_add_l : ∀ u₁ u₂ v, Ω (u₁ + u₂) v = Ω u₁ v + Ω u₂ v)
    (h_add_r : ∀ u v₁ v₂, Ω u (v₁ + v₂) = Ω u v₁ + Ω u v₂)
    (h_smul_l : ∀ (c : R) u v, Ω (c * u.1, c * u.2) v = c * Ω u v)
    (h_smul_r : ∀ (c : R) u v, Ω u (c * v.1, c * v.2) = c * Ω u v)
    (h_diag : ∀ u, Ω u u = 0)
    (h_norm : Ω (1, 0) (0, 1) = 1) :
    ∀ u v : R × R, Ω u v = canonicalWedge u v := by
  intro u v
  have he11 : Ω (1, 0) (1, 0) = 0 := h_diag (1, 0)
  have he22 : Ω (0, 1) (0, 1) = 0 := h_diag (0, 1)
  have hexp : Ω ((1, 0) + (0, 1)) ((1, 0) + (0, 1)) =
      (Ω (1, 0) (1, 0) + Ω (1, 0) (0, 1)) + (Ω (0, 1) (1, 0) + Ω (0, 1) (0, 1)) := by
    rw [h_add_l, h_add_r, h_add_r]
  rw [h_diag ((1, 0) + (0, 1)), he11, h_norm, he22] at hexp
  have he21 : Ω (0, 1) (1, 0) = -1 := by linear_combination -hexp
  have hu : u = (u.1 * (1, 0).1, u.1 * (1, 0).2) + (u.2 * (0, 1).1, u.2 * (0, 1).2) := by
    ext <;> simp
  have hv : v = (v.1 * (1, 0).1, v.1 * (1, 0).2) + (v.2 * (0, 1).1, v.2 * (0, 1).2) := by
    ext <;> simp
  conv_lhs => rw [hu, hv]
  rw [h_add_l, h_add_r, h_add_r,
    h_smul_l u.1 (1, 0), h_smul_l u.1 (1, 0), h_smul_l u.2 (0, 1), h_smul_l u.2 (0, 1),
    h_smul_r v.1 (1, 0) (1, 0), h_smul_r v.2 (1, 0) (0, 1),
    h_smul_r v.1 (0, 1) (1, 0), h_smul_r v.2 (0, 1) (0, 1)]
  rw [he11, h_norm, he21, he22]
  unfold canonicalWedge
  ring

theorem flat_integer_shadow_collapse (D : ℤ → ℤ)
    (h_add : ∀ x y, D (x + y) = D x + D y) (a b : ℤ) :
    canonicalWedge (a, D a) (b, D b) = 0 := by
  have h0 : D 0 = 0 := by
    have h := h_add 0 0
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [hz] at h
    linarith
  have hnat : ∀ n : ℕ, D (n : ℤ) = (n : ℤ) * D 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ k ih =>
      have hk : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk, h_add, ih]
      ring
  have hneg : ∀ x : ℤ, D (-x) = -D x := by
    intro x
    have h := h_add x (-x)
    rw [add_neg_cancel, h0] at h
    linarith
  have hlin : ∀ x : ℤ, D x = x * D 1 := by
    intro x
    rcases Int.eq_nat_or_neg x with ⟨n, rfl | rfl⟩
    · exact hnat n
    · rw [hneg, hnat]
      ring
  unfold canonicalWedge
  rw [hlin a, hlin b]
  ring

theorem polynomial_fiber_wedge_unit (K : Type) [Field K] :
    canonicalWedge ((1 : Polynomial K), Polynomial.derivative (1 : Polynomial K))
      ((Polynomial.X : Polynomial K), Polynomial.derivative (Polynomial.X : Polynomial K)) = 1 := by
  unfold canonicalWedge
  rw [Polynomial.derivative_one, Polynomial.derivative_X]
  ring

/-! ## 2. Outward Realizations: `2×2` Scaling, `SU(2)` Symplectic & Triad Conservation -/

theorem canonicalWedge_linear_map (R : Type) [CommRing R] (α β γ δ : R) (u v : R × R) :
    canonicalWedge (α * u.1 + β * u.2, γ * u.1 + δ * u.2)
      (α * v.1 + β * v.2, γ * v.1 + δ * v.2) = (α * δ - β * γ) * canonicalWedge u v := by
  unfold canonicalWedge
  ring

theorem canonicalWedge_su2_invariant (a b : ℂ) (hnorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (u v : ℂ × ℂ) :
    canonicalWedge (a * u.1 - star b * u.2, b * u.1 + star a * u.2)
      (a * v.1 - star b * v.2, b * v.1 + star a * v.2) = canonicalWedge u v :=
  (LekcjaModulo.FizykaNoweMosty.zadanie43_su2_niezmienniczy_wybor_chi_jedna_osma
    a b hnorm u v 1 0 (by norm_num)).1

theorem canonicalWedge_triad (R : Type) [CommRing R] (u v w : R × R)
    (h1 : u.1 + v.1 = w.1) (h2 : u.2 + v.2 = w.2) :
    canonicalWedge u w = canonicalWedge u v ∧ canonicalWedge w v = canonicalWedge u v := by
  unfold canonicalWedge
  rw [← h1, ← h2]
  constructor <;> ring

/-! ## 3. Arithmetic Helpers & Two-Sided Equivalence (`ArithmeticWedgePostulate ↔ EffectiveAbc`) -/

private lemma rad_dvd_self (n : ℕ) : rad n ∣ n := by
  unfold rad
  exact Nat.prod_primeFactors_dvd n

private lemma coprime_of_rad_dvd {a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.Coprime (rad a) (rad b) :=
  (hcop.coprime_dvd_left (rad_dvd_self a)).coprime_dvd_right (rad_dvd_self b)

private lemma rad_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    rad (a * b) = rad a * rad b := by
  unfold rad
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

private lemma coprime_triple_info {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (habc : a + b = c) (hcop : Nat.Coprime a b) :
    Nat.Coprime a c ∧ Nat.Coprime b c ∧ rad (a * b * c) = rad a * rad b * rad c := by
  have hac : Nat.Coprime a c := by
    rw [← habc]
    exact Nat.coprime_self_add_right.mpr hcop
  have hbc : Nat.Coprime b c := by
    rw [← habc, Nat.add_comm]
    exact Nat.coprime_self_add_right.mpr hcop.symm
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := by
    have hc_pos : 0 < c := habc ▸ Nat.add_pos_left ha b
    exact hc_pos.ne'
  have hab_cop_c : Nat.Coprime (a * b) c := hac.mul_left hbc
  have hrad_ab : rad (a * b) = rad a * rad b := rad_mul_coprime ha0 hb0 hcop
  have hrad_abc : rad (a * b * c) = rad a * rad b * rad c := by
    rw [rad_mul_coprime (mul_ne_zero ha0 hb0) hc0 hab_cop_c, hrad_ab]
  exact ⟨hac, hbc, hrad_abc⟩

theorem arithmetic_wedge_fundamental_lower_bound {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    {da db dc : ℤ} {ga gb gc : ℕ}
    (hadd : da + db = dc)
    (hW_ne : canonicalWedge ((a : ℤ), da) ((b : ℤ), db) ≠ 0)
    (ha_sp : a = ga * rad a) (hb_sp : b = gb * rad b) (hc_sp : c = gc * rad c)
    (hda : (ga : ℤ) ∣ da) (hdb : (gb : ℤ) ∣ db) (hdc : (gc : ℤ) ∣ dc) :
    a * b * c ≤ (canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs * rad (a * b * c) := by
  rcases coprime_triple_info ha hb habc hcop with ⟨hac, hbc, hrad⟩
  let W : ℤ := canonicalWedge ((a : ℤ), da) ((b : ℤ), db)
  have hga_dvd_a : ga ∣ a := ⟨rad a, ha_sp⟩
  have hgb_dvd_b : gb ∣ b := ⟨rad b, hb_sp⟩
  have hgc_dvd_c : gc ∣ c := ⟨rad c, hc_sp⟩
  have hga_dvd_W : (ga : ℤ) ∣ W := by
    have hga_aZ : (ga : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr hga_dvd_a
    dsimp [W]; unfold canonicalWedge
    exact dvd_sub (dvd_mul_of_dvd_left hga_aZ db) (dvd_mul_of_dvd_left hda (b : ℤ))
  have hgb_dvd_W : (gb : ℤ) ∣ W := by
    have hgb_bZ : (gb : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hgb_dvd_b
    dsimp [W, canonicalWedge]
    exact dvd_sub (dvd_mul_of_dvd_right hdb (a : ℤ)) (dvd_mul_of_dvd_right hgb_bZ da)
  have hgc_dvd_W : (gc : ℤ) ∣ W := by
    have habc_Z : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast habc
    have hW_ac : W = (a : ℤ) * dc - da * (c : ℤ) := by
      dsimp [W]; unfold canonicalWedge
      rw [← hadd, ← habc_Z]
      ring
    have hgc_cZ : (gc : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr hgc_dvd_c
    rw [hW_ac]
    exact dvd_sub (dvd_mul_of_dvd_right hdc (a : ℤ)) (dvd_mul_of_dvd_right hgc_cZ da)
  have hdvd_ga : ga ∣ W.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hga_dvd_W)
  have hdvd_gb : gb ∣ W.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hgb_dvd_W)
  have hdvd_gc : gc ∣ W.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hgc_dvd_W)
  have hga_gb : Nat.Coprime ga gb := (hcop.coprime_dvd_left hga_dvd_a).coprime_dvd_right hgb_dvd_b
  have hga_gc : Nat.Coprime ga gc := (hac.coprime_dvd_left hga_dvd_a).coprime_dvd_right hgc_dvd_c
  have hgb_gc : Nat.Coprime gb gc := (hbc.coprime_dvd_left hgb_dvd_b).coprime_dvd_right hgc_dvd_c
  have hgab_gc : Nat.Coprime (ga * gb) gc := hga_gc.mul_left hgb_gc
  have hdvd_all : ga * gb * gc ∣ W.natAbs :=
    hgab_gc.mul_dvd_of_dvd_of_dvd (hga_gb.mul_dvd_of_dvd_of_dvd hdvd_ga hdvd_gb) hdvd_gc
  have hle_g : ga * gb * gc ≤ W.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hW_ne) hdvd_all
  calc
    a * b * c = (ga * rad a) * (gb * rad b) * (gc * rad c) := by
      conv_lhs => rw [ha_sp, hb_sp, hc_sp]
    _ = (ga * gb * gc) * (rad a * rad b * rad c) := by ring
    _ = (ga * gb * gc) * rad (a * b * c) := by rw [hrad]
    _ ≤ W.natAbs * rad (a * b * c) := Nat.mul_le_mul_right _ hle_g

theorem reyssat_refutes_polynomial_wedge_bound :
    ¬ (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        ∃ (da db dc : ℤ) (ga gb gc : ℕ),
          da + db = dc ∧
          canonicalWedge ((a : ℤ), da) ((b : ℤ), db) ≠ 0 ∧
          a = ga * rad a ∧ b = gb * rad b ∧ c = gc * rad c ∧
          (ga : ℤ) ∣ da ∧ (gb : ℤ) ∣ db ∧ (gc : ℤ) ∣ dc ∧
          (canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs ≤ a * b) := by
  intro hpoly
  refine reyssat_refutes_naive_abc fun a b c ha hb hcop habc => ?_
  rcases hpoly a b c ha hb habc hcop with
    ⟨da, db, dc, ga, gb, gc, hadd, hW_ne, ha_sp, hb_sp, hc_sp, hda, hdb, hdc, hW_le⟩
  have hlow := arithmetic_wedge_fundamental_lower_bound
    ha hb habc hcop hadd hW_ne ha_sp hb_sp hc_sp hda hdb hdc
  have hchain : (a * b) * c ≤ (a * b) * rad (a * b * c) :=
    le_trans (by simpa [Nat.mul_assoc] using hlow) (Nat.mul_le_mul_right _ hW_le)
  exact Nat.le_of_mul_le_mul_left hchain (mul_pos ha hb)

theorem arithmetic_wedge_iff_effective_abc (p q K : ℕ) (hq : 0 < q) :
    ArithmeticWedgePostulate p q K ↔ EffectiveAbc p q K := by
  rcases Nat.exists_eq_succ_of_ne_zero hq.ne' with ⟨q', rfl⟩
  constructor
  · intro hpost a b c ha hb habc hcop
    rcases hpost a b c ha hb habc hcop with
      ⟨da, db, dc, ga, gb, gc, hadd, hW_ne, ha_sp, hb_sp, hc_sp, hda, hdb, hdc, harch⟩
    have hlow := arithmetic_wedge_fundamental_lower_bound
      ha hb habc hcop hadd hW_ne ha_sp hb_sp hc_sp hda hdb hdc
    have hlow_q : (a * b) ^ (q' + 1) * c ^ (q' + 1) ≤
        (canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs ^ (q' + 1) *
          (rad (a * b * c)) ^ (q' + 1) := by
      calc
        (a * b) ^ (q' + 1) * c ^ (q' + 1) =
            (a * b * c) ^ (q' + 1) := (mul_pow (a * b) c (q' + 1)).symm
        _ ≤ ((canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs *
              rad (a * b * c)) ^ (q' + 1) :=
              Nat.pow_le_pow_left hlow (q' + 1)
        _ = (canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs ^ (q' + 1) *
              (rad (a * b * c)) ^ (q' + 1) := mul_pow _ _ (q' + 1)
    have hlt : (a * b) ^ (q' + 1) * c ^ (q' + 1) <
        (a * b) ^ (q' + 1) * (K ^ (q' + 1) * (rad (a * b * c)) ^ p) := by
      calc
        (a * b) ^ (q' + 1) * c ^ (q' + 1)
          ≤ (canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs ^ (q' + 1) *
              (rad (a * b * c)) ^ (q' + 1) := hlow_q
        _ < (a * b * K) ^ (q' + 1) * (rad (a * b * c)) ^ p := harch
        _ = (a * b) ^ (q' + 1) * (K ^ (q' + 1) * (rad (a * b * c)) ^ p) := by
              rw [mul_pow (a * b) K (q' + 1)]; ring
    exact Nat.lt_of_mul_lt_mul_left hlt
  · intro habc_hyp a b c ha hb habc hcop
    rcases rad_dvd_self a with ⟨ga, ha_raw⟩
    rcases rad_dvd_self b with ⟨gb, hb_raw⟩
    rcases rad_dvd_self c with ⟨gc, hc_raw⟩
    have ha_sp : a = ga * rad a := ha_raw.trans (mul_comm _ _)
    have hb_sp : b = gb * rad b := hb_raw.trans (mul_comm _ _)
    have hc_sp : c = gc * rad c := hc_raw.trans (mul_comm _ _)
    have hga_pos : 0 < ga :=
      Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at ha_sp; exact ha.ne' ha_sp
    have hgb_pos : 0 < gb :=
      Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hb_sp; exact hb.ne' hb_sp
    have hc_pos : 0 < c := habc ▸ Nat.add_pos_left ha b
    have hgc_pos : 0 < gc :=
      Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hc_sp; exact hc_pos.ne' hc_sp
    have hcop_rarb : Nat.Coprime (rad a) (rad b) := coprime_of_rad_dvd hcop
    have hbez := Nat.gcd_eq_gcd_ab (rad a) (rad b)
    change ((Nat.gcd (rad a) (rad b) : ℕ) : ℤ) = _ at hbez
    rw [hcop_rarb] at hbez
    let u : ℤ := -Nat.gcdB (rad a) (rad b)
    let v : ℤ := Nat.gcdA (rad a) (rad b)
    let da : ℤ := (ga : ℤ) * ((gc : ℤ) * u)
    let db : ℤ := (gb : ℤ) * ((gc : ℤ) * v)
    let dc : ℤ := da + db
    have hW_val : canonicalWedge ((a : ℤ), da) ((b : ℤ), db) = ((ga * gb * gc : ℕ) : ℤ) := by
      unfold canonicalWedge
      have haZ : (a : ℤ) = (ga : ℤ) * (rad a : ℤ) := by exact_mod_cast ha_sp
      have hbZ : (b : ℤ) = (gb : ℤ) * (rad b : ℤ) := by exact_mod_cast hb_sp
      have h1 : (rad a : ℤ) * v - (rad b : ℤ) * u = 1 := by
        dsimp [u, v]
        push_cast at hbez
        linarith
      rw [haZ, hbZ]
      calc
        (ga : ℤ) * (rad a : ℤ) * db - da * ((gb : ℤ) * (rad b : ℤ))
          = (ga : ℤ) * (gb : ℤ) * (gc : ℤ) * ((rad a : ℤ) * v - (rad b : ℤ) * u) := by
              dsimp [da, db]; ring
        _ = (ga : ℤ) * (gb : ℤ) * (gc : ℤ) * 1 := by rw [h1]
        _ = ((ga * gb * gc : ℕ) : ℤ) := by push_cast; ring
    have hg_pos : 0 < ga * gb * gc := mul_pos (mul_pos hga_pos hgb_pos) hgc_pos
    have hW_ne : canonicalWedge ((a : ℤ), da) ((b : ℤ), db) ≠ 0 := by
      rw [hW_val]
      exact Int.natCast_ne_zero.mpr hg_pos.ne'
    have hW_abs : (canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs = ga * gb * gc := by
      rw [hW_val]
      exact Int.natAbs_natCast (ga * gb * gc)
    rcases coprime_triple_info ha hb habc hcop with ⟨_, _, hrad_eq⟩
    have hW_prod : (canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs * rad (a * b * c) =
        a * b * c := by
      rw [hW_abs, hrad_eq]
      conv_rhs => rw [ha_sp, hb_sp, hc_sp]
      ring
    have habc_q : c ^ (q' + 1) < K ^ (q' + 1) * (rad (a * b * c)) ^ p :=
      habc_hyp a b c ha hb habc hcop
    refine ⟨da, db, dc, ga, gb, gc, rfl, hW_ne, ha_sp, hb_sp, hc_sp,
      ⟨(gc : ℤ) * u, rfl⟩, ⟨(gc : ℤ) * v, rfl⟩,
      dvd_add ⟨(ga : ℤ) * u, by dsimp [da]; ring⟩ ⟨(gb : ℤ) * v, by dsimp [db]; ring⟩, ?_⟩
    calc
      (canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs ^ (q' + 1) * (rad (a * b * c)) ^ (q' + 1)
        = ((canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs * rad (a * b * c)) ^ (q' + 1) :=
            (mul_pow _ _ _).symm
      _ = (a * b * c) ^ (q' + 1) := by rw [hW_prod]
      _ = (a * b) ^ (q' + 1) * c ^ (q' + 1) := mul_pow (a * b) c (q' + 1)
      _ < (a * b) ^ (q' + 1) * (K ^ (q' + 1) * (rad (a * b * c)) ^ p) :=
            Nat.mul_lt_mul_of_pos_left habc_q (pow_pos (mul_pos ha hb) (q' + 1))
      _ = (a * b * K) ^ (q' + 1) * (rad (a * b * c)) ^ p := by
            rw [mul_pow (a * b) K (q' + 1)]; ring

theorem bidirectional_wedge_compaction_master :
    Goal_22_BidirectionalWedgeCompaction :=
  ⟨canonicalWedge_rigidity,
   ⟨flat_integer_shadow_collapse, polynomial_fiber_wedge_unit⟩,
   ⟨canonicalWedge_linear_map, canonicalWedge_su2_invariant, canonicalWedge_triad⟩,
   reyssat_refutes_polynomial_wedge_bound,
   arithmetic_wedge_iff_effective_abc⟩

end TorusPhysics.CompactionCore
