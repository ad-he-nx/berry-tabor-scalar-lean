module

public import BerryTabor.FiberChart

@[expose] public section


/-! # The change of density and transported amplitude -/
noncomputable section
namespace BerryTabor.Fiber
open Set Filter Topology MeasureTheory Stationary
open scoped ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P × E m → E m}

namespace Chart
variable (c : Chart g) {a : P × E m → ℂ}

theorem det_ne_zero {p : P} {x : E m} (hx : x ∈ c.sectionAt p) :
    (fderiv ℝ (c.back p) x).det ≠ 0 := by
  let f (z : E m) := g (p,z)
  have hc : ContDiff ℝ ∞ f := c.smooth.comp (contDiff_const.prodMk contDiff_id)
  have ha := ((hc.differentiable (by simp)) (c.back p x)).hasFDerivAt
  have hb := ((c.back_smooth hx).differentiableAt (by simp)).hasFDerivAt
  have he : f ∘ c.back p =ᶠ[𝓝 x] id :=
    ((c.open_section p).eventually_mem hx).mono (fun y hy => c.right hy)
  have hi := (ha.comp x hb).congr_of_eventuallyEq he.symm
  have hh := congrArg (fun T : E m →L[ℝ] E m => T.det) hi.fderiv
  simp only [fderiv_id,ContinuousLinearMap.det,ContinuousLinearMap.coe_id,LinearMap.det_id] at hh
  change (1:ℝ) = LinearMap.det ((fderiv ℝ f (c.back p x)).toLinearMap.comp
    (fderiv ℝ (c.back p) x).toLinearMap) at hh
  rw [LinearMap.det_comp] at hh
  intro h
  change LinearMap.det _ = 0 at h
  rw [h,mul_zero] at hh
  exact one_ne_zero hh


def transverse (y : P × E m) : E m →L[ℝ] E m :=
  ((ContinuousLinearMap.snd ℝ P (E m)).comp (fderiv ℝ c.e.symm y)).comp
    (ContinuousLinearMap.inr ℝ P (E m))

theorem transverse_eq {p : P} {x : E m} (hx : (p,x) ∈ c.D) :
    c.transverse (p,x) = fderiv ℝ (c.back p) x := by
  have he : HasFDerivAt (fun z : E m => (p,z)) (ContinuousLinearMap.inr ℝ P (E m)) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hc := ((c.inverse (p,x) hx).differentiableAt (by simp)).hasFDerivAt
  have hu : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ P (E m)) (c.e.symm (p,x)) :=
    hasFDerivAt_snd
  exact ((hu.comp (p,x) hc).comp x he).fderiv.symm


def density (y : P × E m) := |(c.transverse y).det|

def pull (a : P × E m → ℂ) : P × E m → ℂ :=
  c.D.indicator fun y => c.density y • a (c.e.symm y)

theorem smooth_density {y : P × E m} (hy : y ∈ c.D) : ContDiffAt ℝ ∞ c.density y := by
  have hh : ContDiffAt ℝ ∞ c.transverse y :=
    (contDiffAt_const.clm_comp ((c.inverse y hy).fderiv_right (m := ∞) (by simp))).clm_comp
      contDiffAt_const
  apply (Morse.det_smooth.contDiffAt.comp y hh).abs
  rcases y with ⟨p,x⟩
  change (c.transverse (p,x)).det ≠ 0
  rw [c.transverse_eq hy]
  exact c.det_ne_zero (p := p) (x := x) hy

theorem support_pull (a : P × E m → ℂ) :
    Function.support (c.pull a) ⊆ c.e '' tsupport a := by
  intro y hy
  have hd : y ∈ c.D := by
    by_contra hn
    exact hy (indicator_of_notMem hn _)
  have he : a (c.e.symm y) ≠ 0 := by
    intro he
    apply hy
    rw [pull,indicator_of_mem hd,he,smul_zero]
  exact ⟨c.e.symm y,subset_closure he,c.e.right_inv (c.target hd)⟩

theorem image_compact (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain) :
    IsCompact (c.e '' tsupport a) :=
  ha.image_of_continuousOn (c.e.continuousOn.mono (hs.trans c.subset_source))

theorem compact_pull (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain) :
    HasCompactSupport (c.pull a) :=
  HasCompactSupport.of_support_subset_isCompact (c.image_compact ha hs) (c.support_pull a)

theorem smooth_pull (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain)
    (hd : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (c.pull a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ c.D
  · apply ((c.smooth_density hx).smul (hd.contDiffAt.comp x
      (c.inverse x hx))).congr_of_eventuallyEq
    filter_upwards [c.opened.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hn : x ∉ c.e '' tsupport a := by
    rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hs hy
    exact hx (by rwa [c.e.right_inv (c.target hz)])
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [(c.image_compact ha hs).isClosed.isOpen_compl.mem_nhds hn] with y hy
  exact by_contra fun h => hy (c.support_pull a h)

end Chart
end BerryTabor.Fiber
