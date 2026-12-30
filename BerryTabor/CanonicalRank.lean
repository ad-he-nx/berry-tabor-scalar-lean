module

public import BerryTabor.CanonicalAxes
public import BerryTabor.RareCriticalLocal

@[expose] public section


/-! # The sheared phase is regular on a full neighborhood of its critical set -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Nonstationary (Variables)
open Critical (axis gradient Base)

variable {m : ℕ} (e : Variables m ≃L[ℝ] V × V)
variable {q p : V × V → V} {t : ℝ} {z : V × V → V × V} {y : V × V}
variable {S : V × V → ℝ}

theorem derivative_packed (hs : ContDiff ℝ ∞ S) (t : ℝ) (u v : Base m m) :
    fderiv ℝ (packed e S t) u v =
      fderiv ℝ (kernel S t) (e u.1,e u.2) (e v.1,e v.2) := by
  let L := (e.prodCongr e).toContinuousLinearMap
  have he := (((smooth_kernel hs t).differentiable (by simp)) (L u)).hasFDerivAt.comp u
    L.hasFDerivAt
  exact DFunLike.congr_fun he.fderiv v

theorem gradient_eq (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) {w : Variables m}
    (h : GeneratedAt q p t z S (e w)) (v : Variables m) :
    gradient (packed e S t) (v,w) = matrix e t (v - e.symm (base q z (e w))) := by
  funext i
  rw [Critical.gradient,derivative_packed e hs,h.dk hs ht,matrix_apply,map_zero,map_sub,
    e.apply_symm_apply]
  simp only [base,Prod.fst_zero,Prod.snd_zero,inner_zero_right,sub_zero,zero_add,Prod.fst_sub,Prod.snd_sub,neg_sub]

theorem critical_iff (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) {w : Variables m}
    (h : GeneratedAt q p t z S (e w)) (v : Variables m) :
    gradient (packed e S t) (v,w) = 0 ↔ e v = base q z (e w) := by
  rw [gradient_eq e hs ht h,← (matrix e t).map_zero,(inj e ht).eq_iff,
    sub_eq_zero,ContinuousLinearEquiv.eq_symm_apply]


theorem full_rank (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) {w : Variables m}
    (h : GeneratedAt q p t z S (e w)) (v : Variables m) :
    Function.Surjective (fderiv ℝ (gradient (packed e S t)) (v,w)) := by
  let i (x : Variables m) := (x,w)
  have he : gradient (packed e S t) ∘ i = fun x =>
      matrix e t (x - e.symm (base q z (e w))) := funext (gradient_eq e hs ht h)
  have hc := Critical.gradient_smooth (smooth_packed e hs t)
  have hd := ((hc.differentiable (by simp)) (i v)).hasFDerivAt.comp v
    ((hasFDerivAt_id v).prodMk (hasFDerivAt_const w v))
  change HasFDerivAt (gradient (packed e S t) ∘ i) _ v at hd
  rw [he] at hd
  have hm := (matrix e t).hasFDerivAt.comp v
    ((hasFDerivAt_id v).sub_const (e.symm (base q z (e w))))
  intro g
  obtain ⟨a,ha⟩ := surj e ht g
  exact ⟨(a,0),(DFunLike.congr_fun (hd.unique hm) a).trans ha⟩

end BerryTabor.Canonical
