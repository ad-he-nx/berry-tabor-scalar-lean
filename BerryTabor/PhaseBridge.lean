module

public import BerryTabor.CanonicalPhase
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section


/-!
# Transverse stationary points for two shears

In the product of two canonical columns, leave the first mixed position
`y` free.  The two transverse variables are the physical position `x` and
the second mixed position `w`.  The two projections need to be regular,
but neither their difference nor the projection to configuration space
needs to be regular. In particular this argument also handles equal shears.
-/

noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Difference of phases with the first generating function suppressed.
The omitted term depends only on the parameters. -/
def transverse (S : V × V → ℝ) (s t : ℝ) (u : V × V) (b : V × V) :=
  phase S s (b.1,b.2,u.2) + (2*t)⁻¹ * ⟪u.1-b.1,u.1-b.1⟫

/-- Two blocks of the gradient in physical and second mixed coordinates. -/
def slope (p : V × V → V) (z : V × V → V × V) (s t : ℝ) (u b : V × V) :=
  (s⁻¹ • (b.2-b.1) - t⁻¹ • (u.1-b.1), p (z (b.2,u.2)) - s⁻¹ • (b.2-b.1))

variable {q p : V × V → V} {s t : ℝ} {S : V × V → ℝ}
    {z : V × V → V × V} {u b r : V × V}

theorem derivative (h : GeneratedAt q p s z S (b.2,u.2)) :
    fderiv ℝ (transverse S s t u) b = pair (slope p z s t u b) := by
  let i (x : V × V) := (x.1,x.2,u.2)
  have hl := hasFDerivAt_fst (𝕜 := ℝ) (p := b)
  have hr := hasFDerivAt_snd (𝕜 := ℝ) (p := b)
  have hi := hl.prodMk (hr.prodMk (hasFDerivAt_const u.2 b))
  have hd := HasFDerivAt.comp (f := i) b
    ((h.smooth b.1).differentiableAt (by simp)).hasFDerivAt hi
  have he := (hasFDerivAt_const u.1 b (𝕜 := ℝ)).sub hl
  have hh := hd.add ((he.inner ℝ he).const_mul ((2*t)⁻¹))
  rw [show fderiv ℝ (transverse S s t u) b = _ from hh.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ (phase S s) (b.1,b.2,u.2) (v.1,v.2,0) +
    (2*t)⁻¹ * (⟪u.1-b.1,(0:V)-v.1⟫ + ⟪(0:V)-v.1,u.1-b.1⟫) = _
  rw [h.differential, pair_apply, real_inner_comm (u.1-b.1) ((0:V)-v.1)]
  simp only [slope, auxiliary, momentum, inner_zero_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, mul_inv_rev]
  ring

theorem pair_zero {x : V × V} : pair x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  have hf := DFunLike.congr_fun h (x.1,0)
  have hs := DFunLike.congr_fun h (0,x.2)
  simp only [pair_apply,inner_zero_right,add_zero,zero_add,
    zero_apply,inner_self_eq_zero] at hf hs
  exact Prod.ext hf hs

/-- Stationarity identifies the physical point and the first mixed
projection of the right-hand branch, including its action. -/
theorem critical_iff (hs : s ≠ 0) (ht : t ≠ 0)
    (h : GeneratedAt q p s z S (b.2,u.2)) :
    fderiv ℝ (transverse S s t u) b = 0 ↔
      b.1 = q (z (b.2,u.2)) ∧ project q p t (z (b.2,u.2)) = u := by
  rw [derivative h,pair_zero]
  let a := z (b.2,u.2)
  have hw : q a + s • p a = b.2 := congrArg Prod.fst h.1.2.2.1
  have hj : a.2 = u.2 := (congrArg Prod.snd h.1.2.2.1 : (project q p s a).2 = _)
  constructor
  · intro hb
    have h₁ : s⁻¹ • (b.2-b.1) - t⁻¹ • (u.1-b.1) = 0 := congrArg Prod.fst hb
    have h₂ : p a - s⁻¹ • (b.2-b.1) = 0 := congrArg Prod.snd hb
    have hx : b.1 = q a := by
      have he := congrArg (s • ·) (sub_eq_zero.mp h₂)
      rw [smul_inv_smul₀ hs,← hw] at he
      exact add_left_cancel ((sub_eq_iff_eq_add.mp he.symm).symm.trans (add_comm _ _))
    refine ⟨hx,Prod.ext ?_ hj⟩
    have he := congrArg (t • ·) ((sub_eq_zero.mp h₂).trans (sub_eq_zero.mp h₁))
    rw [smul_inv_smul₀ ht,hx] at he
    change q a + t • p a = _
    rw [he]; abel
  · rintro ⟨hx,hu⟩
    have hy : q a + t • p a = u.1 := congrArg Prod.fst hu
    change b.1 = q a at hx
    change (s⁻¹ • (b.2-b.1) - t⁻¹ • (u.1-b.1), p a - s⁻¹ • (b.2-b.1)) = 0
    rw [hx,← hw,← hy,add_sub_cancel_left,add_sub_cancel_left,
      inv_smul_smul₀ hs,inv_smul_smul₀ ht,sub_self]
    rfl
end BerryTabor.Canonical.PhaseBridge
