module

public import BerryTabor.MorsePull

@[expose] public section


/-! # Joint support and regularity of the Morse pullback -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology Stationary MeasureTheory
open scoped ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E m → ℝ}

namespace Joint
variable (c : Joint f) {a : P × E m → ℂ}

def density (y : P × E m) := |(c.transverse y).det|

def pull (a : P × E m → ℂ) : P × E m → ℂ :=
  c.core.indicator fun y => c.density y • a (c.e.symm y)

theorem smooth_density {y : P × E m} (hy : y ∈ c.core) : ContDiffAt ℝ ∞ c.density y := by
  have hh : ContDiffAt ℝ ∞ c.transverse y :=
    (contDiffAt_const.clm_comp ((c.inverse y hy.1).fderiv_right (m := ∞) (by simp))).clm_comp
      contDiffAt_const
  apply (det_smooth.contDiffAt.comp y hh).abs
  rcases y with ⟨p,x⟩
  have hp : p ∈ c.base := hy.2
  change (c.transverse (p,x)).det ≠ 0
  rw [c.transverse_eq hp hy.1]
  exact (c.chart hp).det_ne_zero hy.1

theorem support_pull (a : P × E m → ℂ) :
    Function.support (c.pull a) ⊆ c.e '' tsupport a := by
  intro y hy
  have hd : y ∈ c.core := by
    by_contra hn
    exact hy (indicator_of_notMem hn _)
  have he : a (c.e.symm y) ≠ 0 := by
    intro he
    apply hy
    rw [pull,indicator_of_mem hd,he,smul_zero]
  exact ⟨c.e.symm y,subset_closure he,c.e.right_inv (c.target hd.1)⟩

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
  by_cases hx : x ∈ c.core
  · apply ((c.smooth_density hx).smul (hd.contDiffAt.comp x
      (c.inverse x hx.1))).congr_of_eventuallyEq
    filter_upwards [c.core_open.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hn : x ∉ c.e '' tsupport a := by
    rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hs hy
    exact hx (by rwa [c.e.right_inv (c.target hz.1)])
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [(c.image_compact ha hs).isClosed.isOpen_compl.mem_nhds hn] with y hy
  exact by_contra fun h => hy (c.support_pull a h)

end Joint
end BerryTabor.Morse
