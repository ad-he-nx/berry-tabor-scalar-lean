module

public import BerryTabor.ConcentrationUnitGeometry

@[expose] public section


/-! # Shift-uniform mass bounds on the full cube and each active core -/

open Filter MeasureTheory Topology

noncomputable section

namespace BerryTabor.Rare.Box.UnitGrid

variable {d : ℕ} {h r : ℝ}

theorem patch_mass {J : Type} {s : Finset J} (P : Patch J s d h r)
    (hh : 0 < h) (hr : h ≤ r) : (s.card : ℝ)*h^d ≤ (3*r)^d := by
  rcases s.eq_empty_or_nonempty with hem|⟨l,hl⟩
  · rw [hem,Finset.card_empty,Nat.cast_zero,zero_mul]
    have := hh.trans_le hr
    positivity
  have hc : s.card ≤
      (Fintype.piFinset (fun k => Grid.intBall (P.label l k) (r/h))).card := by
    refine Finset.card_le_card_of_injOn P.label ?_ P.inj
    intro i hi
    refine Fintype.mem_piFinset.mpr fun k => Grid.mem_intBall ?_
    rw [le_div_iff₀ hh,mul_comm,← P.gap hh.le]
    exact (coordinate_le _ _ _).trans (core_diameter (hh.le.trans hr) (P.inside i hi) (P.inside l hl))
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (pow_nonneg hh.le d)).trans
    (Grid.transverse_count _ hh hr)

theorem active_mass (r : Ready h) (u : Shift d) (q : Q d h) :
    ((active h u q).card : ℝ)*h^d ≤ 3^d / (dyadicScale h : ℝ)^(2*d) := by
  apply (patch_mass (patch r u q) r.positive r.large).trans
  apply (pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    (r.positive.le.trans r.large)) (mul_le_mul_of_nonneg_left (side_le h) (by norm_num)) d).trans
  rw [Scale.width, ← mul_div_assoc,mul_one,div_pow,pow_mul]

theorem boundedMass (H : Point d → ℝ) (s : ℝ → Shift d) :
    BoundedMass d (fun h => spectrum H h (s h)) := by
  refine ⟨3^d,by positivity,?_⟩
  filter_upwards [Scale.band] with h hh
  change h^d * (Fintype.card ↥(all h (s h)) : ℝ) ≤ _
  rw [Fintype.card_coe,mul_comm]
  simpa only [mul_one] using patch_mass (all_patch hh.1 (s h)) hh.1 hh.2.1

end BerryTabor.Rare.Box.UnitGrid
