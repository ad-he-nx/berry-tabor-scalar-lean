module

public import BerryTabor.StationaryEvolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section


/-! # Normalizing the real split quadratic form -/
noncomputable section
namespace BerryTabor.Bilinear
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ}


def perm (m : ℕ) : E (m+m) ≃ₗᵢ[ℝ] WithLp 2 (E m × E m) :=
  (LinearIsometryEquiv.piLpCongrLeft (p := 2) (𝕜 := ℝ) (E := ℝ)
    (finSumFinEquiv (m := m) (n := m)).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))

def split (m : ℕ) : E (m+m) ≃L[ℝ] E m × E m :=
  (perm m).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

theorem split_volume (m : ℕ) : MeasurePreserving (split m) :=
  (WithLp.volume_preserving_ofLp _ _).comp (perm m).measurePreserving

def signs (m : ℕ) (i : Fin (m+m)) : ℝ :=
  Sum.elim (fun _ => 1) (fun _ => -1) (finSumFinEquiv.symm i : Fin m ⊕ Fin m)

theorem split_form (x : E (m+m)) :
    form (signs m) x = ‖(split m x).1‖^2 - ‖(split m x).2‖^2 := by
  rw [form,← (finSumFinEquiv (m := m) (n := m)).sum_comp,Fintype.sum_sum_type]
  simp only [signs,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,one_mul,
    neg_mul,Finset.sum_neg_distrib,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,sub_eq_add_neg]
  rfl

end BerryTabor.Bilinear

