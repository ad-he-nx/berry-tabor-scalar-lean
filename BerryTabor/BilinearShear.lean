module

public import BerryTabor.BilinearSplit
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section


/-! # Triangular measure-preserving changes of variables -/
noncomputable section
namespace BerryTabor.Bilinear
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ}


def shear (f : E m → E m) (x : E m × E m) := (x.1,f x.1 + x.2)

theorem volume_shear {f : E m → E m} (hf : Continuous f) :
    MeasurePreserving (shear f) := by
  apply (MeasurePreserving.id volume).skew_product (g := fun a b => f a + b)
  · exact ((hf.comp continuous_fst).add continuous_snd).measurable
  · exact Eventually.of_forall fun x => (measurePreserving_add_left volume (f x)).map_eq

def rotate (x : E m × E m) :=
  (x.1+x.2,(-1/2:ℝ) • (x.1+x.2) + x.2)

theorem volume_rotate (m : ℕ) : MeasurePreserving (rotate (m := m)) := by
  have hs : MeasurePreserving (fun x : E m × E m => (x.1+x.2,x.2)) :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
      ((measurePreserving_prod_add_right volume volume).comp Measure.measurePreserving_swap)
  exact (volume_shear (f := fun x => (-1/2:ℝ) • x) (by fun_prop)).comp hs


theorem identity_rotate (x : E m × E m) :
    -2 * ⟪(rotate x).2,(rotate x).1⟫ = ‖x.1‖^2 - ‖x.2‖^2 := by
  simp only [rotate,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_comm x.1 x.2]
  ring

def unrotate (x : E m × E m) :=
  let v := (1/2:ℝ) • x.1 + x.2
  (x.1-v,v)

theorem left_rotate (x : E m × E m) : unrotate (rotate x) = x := by
  simp only [unrotate,rotate,← add_assoc,← add_smul]
  norm_num

theorem right_rotate (x : E m × E m) : rotate (unrotate x) = x := by
  simp only [unrotate,rotate,sub_add_cancel]
  rw [← add_assoc,← add_smul]
  norm_num

end BerryTabor.Bilinear

