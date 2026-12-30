module

public import BerryTabor.ConcentrationPotentialLaw

@[expose] public section


/-!
# A non-vacuous annular family

On the annulus 1 < |I|² < 4 allow arbitrary smooth variations of |I|²
which vanish outside it. Every member is elliptic and every proper
interior energy window is admissible, even for large variations.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.Potential

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (GrowingLower Controlled)
open SmoothLower (Weight Wave)
open scoped ContDiff ENNReal ComplexConjugate Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


open Matching (TorusSpace)

variable {d n : ℕ}

/-- The Euclidean kinetic energy on action space. -/
def kinetic (d : ℕ) : Batch.FunctionSpace d :=
  ⟨fun x => ∑ i, (x i)^2,by fun_prop⟩

def annulus (d : ℕ) : Set (Point d) := (kinetic d).val ⁻¹' Ioo 1 4

theorem annulus_open (d : ℕ) : IsOpen (annulus d) :=
  isOpen_Ioo.preimage (kinetic d).smooth.continuous

theorem kinetic_bounds (x : Point d) :
    ‖x‖^2 ≤ (kinetic d).val x ∧ (kinetic d).val x ≤ d * ‖x‖^2 := by
  change ‖x‖^2 ≤ ∑ i, (x i)^2 ∧ (∑ i, (x i)^2) ≤ (d:ℝ) * ‖x‖^2
  have hn : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · have hh : ‖x‖ ≤ Real.sqrt (∑ i, (x i)^2) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      rw [Real.norm_eq_abs]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ _)
    exact (pow_le_pow_left₀ (norm_nonneg x) hh 2).trans_eq (Real.sq_sqrt hn)
  have he (i : Fin d) : (x i)^2 ≤ ‖x‖^2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (x i)^2) (‖x‖^2) (fun i _ => he i)

/-- The variations have the induced smooth topology. -/
abbrev Changes (d : ℕ) := ↥(Cube.supported (annulus d))

def energy (u : Changes d) := Cube.translate (kinetic d) u.val

theorem outside (u : Changes d) {x : Point d} (hx : x ∉ annulus d) :
    (energy u).val x = (kinetic d).val x := by
  change (kinetic d).val x + u.val.val x = _
  rw [u.property x hx,add_zero]

theorem elliptic [NeZero d] (u : Changes d) : Elliptic (energy u) 2 := by
  refine ⟨by norm_num,1/4,d,3,by norm_num,Nat.cast_pos.mpr (NeZero.pos _),fun x hx => ?_⟩
  obtain ⟨hl,hu⟩ := kinetic_bounds x
  have ha : x ∉ annulus d := fun h =>
    (not_lt.mpr (show 4 ≤ (kinetic d).val x by nlinarith)) h.2
  rw [outside u ha,growthRate,Real.rpow_two]
  exact ⟨by nlinarith,hu.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))⟩

theorem contained (u : Changes d) {a b : ℝ} (ha : 1 < a) (hb : b < 4) :
    (energy u).val ⁻¹' Icc a b ⊆ annulus d := by
  intro x hx
  by_contra hn
  change (energy u).val x ∈ Icc a b at hx
  rw [outside u hn] at hx
  exact hn ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩

theorem window [NeZero d] (u : Changes d) {a b : ℝ} (ha : 1 < a) (hab : a < b) (hb : b < 4) :
    PhaseWindow volume (energy u).val a b := by
  let f := (energy u).val
  have hc : Continuous f := (energy u).smooth.continuous
  have h₀ : (kinetic d).val 0 = 0 := by simp [kinetic]
  have hz : f 0 = 0 := (outside u (x := 0)
    (fun hx => (not_lt.mpr (h₀.trans_le zero_le_one)) hx.1)).trans h₀
  let y : Point d := fun _ => 3
  have hh : 3 ≤ ‖y‖ := by simp [y]
  have he : 4 ≤ (kinetic d).val y := by nlinarith [(kinetic_bounds y).1]
  have hy : 4 ≤ f y := he.trans_eq (outside u (x := y) (fun h => he.not_gt h.2)).symm
  obtain ⟨z,haz,hzb⟩ := exists_between hab
  obtain ⟨x,_,hx⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (0 : Point d)) (mem_univ y) hc.continuousOn
    (show z ∈ Icc (f 0) (f y) from ⟨by linarith,by linarith⟩)
  have hs : (f ⁻¹' Ioo a b).Nonempty := ⟨x,by change f x ∈ Ioo a b; rw [hx]; exact ⟨haz,hzb⟩⟩
  have hp := (isOpen_Ioo.preimage hc).measure_pos volume hs
  have hm : volume (f ⁻¹' Icc a b) ≠ ⊤ :=
    (((elliptic u).sublevels b).subset (preimage_mono Icc_subset_Iic_self)).measure_lt_top.ne
  refine ⟨hc.measurable,hab.le,hm,ENNReal.toReal_pos ?_ hm,?_⟩
  · exact (hp.trans_le (measure_mono (preimage_mono Ioo_subset_Icc_self))).ne'
  exact (((elliptic u).sublevels a).subset
    (preimage_mono Iio_subset_Iic_self)).measure_lt_top.ne

end BerryTabor.Toroidal.Angular.Potential
