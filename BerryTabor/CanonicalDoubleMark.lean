module

public import BerryTabor.CanonicalDouble

@[expose] public section


/-! # The mixed stationary point is the configuration position -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

theorem transverse_value (h : GeneratedAt q p t z S y) (I : E m) :
    Bilinear.mean (transverse S t) ((0,y.1,I,y.2),0) = q (z y) := by
  let w : Input m := (0,y.1,I,y.2)
  let r := (w,(0 : E m))
  apply (InnerProductSpace.toDual ℝ (E m)).injective
  ext v
  rw [Bilinear.mean,LinearIsometryEquiv.apply_symm_apply,Bilinear.quotient_zero]
  let L : Input m × E m → E m × E m := fun u => (u.1.2.1 - t • u.2,u.1.2.2.2)
  have he : HasFDerivAt S (form p z y) (L r) := by simpa [L,r,w] using h.2.2
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := r)).snd
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := r)
  have hd := HasFDerivAt.comp (f := L) r he
    ((h₁.fst.sub (h₂.const_smul t)).prodMk h₁.snd.snd)
  have hh := (hd.add (h₁.fst.inner ℝ h₂)).sub ((h₂.inner ℝ h₂).const_mul (t/2))

  rw [show fderiv ℝ (transverse S t) r = _ from hh.fderiv]
  change ⟪p (z y),(0:Input m).2.1 - t • v⟫ + ⟪(z y).1,(0:Input m).2.2.2⟫ +
    (⟪y.1,v⟫ + ⟪(0:Input m).2.1,(0:E m)⟫) -
    t/2 * (⟪(0:E m),v⟫ + ⟪v,(0:E m)⟫) = ⟪q (z y),v⟫
  have heq : q (z y) + t • p (z y) = y.1 := congrArg Prod.fst h.1.2.2.1
  rw [← heq]
  simp [inner_add_left,real_inner_smul_left,real_inner_smul_right]

end BerryTabor.Canonical
