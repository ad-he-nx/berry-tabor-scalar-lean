module

public import BerryTabor.MorseParametric

@[expose] public section


/-! # The restriction of a parameter-preserving change to a fixed fiber -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology

variable {V P : Type} [TopologicalSpace P] [TopologicalSpace V]
    (e : OpenPartialHomeomorph (P × V) (P × V)) (h : ∀ z, (e z).1 = z.1)
    (p : P)

include h in
theorem unpair (x : V) : (p,(e (p,x)).2) = e (p,x) :=
  Prod.ext (h (p,x)).symm rfl

include h in
theorem unpair_inv {x : V} (hx : (p,x) ∈ e.target) :
    (p,(e.symm (p,x)).2) = e.symm (p,x) := by
  refine Prod.ext ?_ rfl
  change p = (e.symm (p,x)).1
  rw [← h (e.symm (p,x)),e.right_inv hx]

include h in
def fiber : OpenPartialHomeomorph V V where
  toFun x := (e (p,x)).2
  invFun x := (e.symm (p,x)).2
  source := Prod.mk p ⁻¹' e.source
  target := Prod.mk p ⁻¹' e.target
  map_source' x hx := by rw [mem_preimage,unpair e h]; exact e.map_source hx
  map_target' x hx := by rw [mem_preimage,unpair_inv e h p hx]; exact e.map_target hx
  left_inv' x hx := by simp only [unpair e h,e.left_inv hx]
  right_inv' x hx := by simp only [unpair_inv e h p hx,e.right_inv hx]
  open_source := e.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := (e.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (mapsTo_preimage _ _)).snd
  continuousOn_invFun := (e.symm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (mapsTo_preimage _ _)).snd

end BerryTabor.Morse
