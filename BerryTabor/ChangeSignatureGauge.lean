module

public import BerryTabor.ChangeSignaturePhase
public import BerryTabor.MaslovPeriodic

@[expose] public section


/-!
# Calibration of nonlinear chart factors to one Maslov lift

A reference configuration need not use the same shear as its neighbors.
Subtract its projection signature from its already calibrated phase.
The resulting common gauge is independent of every reference shear.
-/

noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology Stationary Maslov
open scoped RealInnerProductSpace ContDiff ComplexConjugate

variable {d : ℕ} {a : E d × E d} {s t : ℝ} {q p Q P : E d × E d → E d}

theorem change_id : Change q p q p a id := by
  refine ⟨contDiff_id,Eventually.of_forall fun x => ?_,Eventually.of_forall fun x => ?_⟩
  · rw [fderiv_id]
    exact Function.injective_id
  · exact ⟨rfl,fun u => by rw [fderiv_id]; rfl⟩

def gauge (G : Generator q p a t) (α : ℝ) :=
  unitWeight G α * (phaseAt q p t a)⁻¹

variable (G : Generator q p a t) (H : Generator q p a s)

private theorem calibrated (hs : ContDiff ℝ ∞ H.S) (α : ℝ) :
    unitWeight G α * (unitWeight H α)⁻¹ =
      phaseAt q p t a * (phaseAt q p s a)⁻¹ := by
  let e := Bilinear.split d
  obtain ⟨g,hg,he,hc,D,hD⟩ := extended G H id e change_id hs
  obtain ⟨c⟩ := Morse.joint_exists D hg hc hD
  have hh := (germ_slice G H id e he).self_of_nhds
  have hl := Maslov.fresnel_at G H hs _ (Morse.smooth_slice hg 0) hh
    (c.chart c.base_zero) α (show (0:ℝ) < 1 by norm_num)
  have hr := chart_factor G H e change_id hs (Morse.smooth_slice hg 0) hh
    (c.chart c.base_zero) 1 (show (0:ℝ) < 1 by norm_num)
  have hi := hl.symm.trans hr
  apply Circle.ext
  simpa only [Complex.ofReal_one,one_pow,one_mul,corrected,Circle.coe_mul,
    Circle.coe_inv_eq_conj] using hi

theorem gauge_independent (α : ℝ) : gauge G α = gauge H α := by
  obtain ⟨S,hS,h⟩ := H.extend
  let R : Generator q p a s := ⟨H.pos,H.z,S,H.source,h⟩
  have he : unitWeight G α * (unitWeight H α)⁻¹ =
      phaseAt q p t a * (phaseAt q p s a)⁻¹ := calibrated G R hS α
  calc
    _ = (unitWeight G α * (unitWeight H α)⁻¹) * unitWeight H α * (phaseAt q p t a)⁻¹ := by
      rw [gauge,mul_assoc (unitWeight G α),inv_mul_cancel,mul_one]
    _ = (phaseAt q p t a * (phaseAt q p s a)⁻¹) * unitWeight H α * (phaseAt q p t a)⁻¹ := by rw [he]
    _ = gauge H α * (phaseAt q p t a * (phaseAt q p t a)⁻¹) := by unfold gauge; ac_rfl
    _ = _ := by rw [mul_inv_cancel,mul_one]

theorem calibrated_value (α : ℝ) : corrected (gauge G α) q p s a = unitWeight H α := by
  rw [gauge_independent G H α,corrected,gauge,mul_assoc,inv_mul_cancel,mul_one]

end BerryTabor.Canonical.Transport.Inertia
