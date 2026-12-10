/-
Adaptacja fragmentów CompactionCore.lean, e3ad3d6.
Copyright (c) 2026 Szymon Fiedorowicz. Apache-2.0.
Twierdzenie o wszystkich osiągalnych wartościach złożono na potrzeby audytu.
-/
import TorusPhysics.Spec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace AudytWave2
open TorusPhysics.Spec

/-- Przy g_x rad(x) = x wartości wyznacznika addytywnych podniesień
    z podzielnościami g_x są dokładnie wielokrotnościami g_a g_b g_c. -/
theorem klin_osiagalny_iff {a b c ga gb gc : ℕ}
    (habc : a + b = c) (hcop : Nat.Coprime a b)
    (ha_sp : a = ga * rad a) (hb_sp : b = gb * rad b) (hc_sp : c = gc * rad c)
    (w : ℤ) :
    (∃ da db dc : ℤ, da + db = dc ∧ (ga : ℤ) ∣ da ∧ (gb : ℤ) ∣ db ∧
      (gc : ℤ) ∣ dc ∧ canonicalWedge ((a : ℤ), da) ((b : ℤ), db) = w) ↔
    ((ga * gb * gc : ℕ) : ℤ) ∣ w := by
  constructor
  · rintro ⟨da, db, dc, hadd, hda, hdb, hdc, rfl⟩
    have hac : Nat.Coprime a c := by
      rw [← habc]
      exact Nat.coprime_self_add_right.mpr hcop
    have hbc : Nat.Coprime b c := by
      rw [← habc, Nat.add_comm]
      exact Nat.coprime_self_add_right.mpr hcop.symm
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
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd_all)
  · rintro ⟨k, rfl⟩
    have hra : rad a ∣ a := Nat.prod_primeFactors_dvd a
    have hrb : rad b ∣ b := Nat.prod_primeFactors_dvd b
    have hcop_rarb := (hcop.coprime_dvd_left hra).coprime_dvd_right hrb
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
    refine ⟨da*k, db*k, dc*k, by dsimp [dc]; ring,
      ⟨gc*u*k, by dsimp [da]; ring⟩, ⟨gc*v*k, by dsimp [db]; ring⟩,
      ⟨(ga*u + gb*v)*k, by dsimp [dc, da, db]; ring⟩, ?_⟩
    rw [← hW_val]
    unfold canonicalWedge
    ring

#print axioms klin_osiagalny_iff

end AudytWave2
