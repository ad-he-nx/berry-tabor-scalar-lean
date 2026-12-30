module

public import BerryTabor.MorseJacobian

@[expose] public section


/-! # Smooth compact amplitudes transported through a Morse chart -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology Stationary MeasureTheory
open scoped ContDiff

variable {m : ℕ} {f : E m → ℝ}


namespace Chart
variable (c : Chart f) {a : E m → ℂ}

def domain := c.e '' c.D

theorem domain_open : IsOpen c.domain := c.e.isOpen_image_of_subset_source c.opened c.source

theorem zero_mem : (0 : E m) ∈ c.domain := ⟨0,c.center,c.origin⟩

theorem target : c.domain ⊆ c.e.target :=
  image_subset_iff.mpr fun _ hx => c.e.map_source (c.source hx)

def pull (a : E m → ℂ) : E m → ℂ :=
  c.D.indicator fun x => c.density x • a (c.e x)

theorem support_pull (a : E m → ℂ) :
    Function.support (c.pull a) ⊆ c.e.symm '' tsupport a := by
  intro x hx
  have hd : x ∈ c.D := by
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  have he : a (c.e x) ≠ 0 := by
    intro he
    apply hx
    rw [pull,indicator_of_mem hd,he,smul_zero]
  exact ⟨c.e x,subset_closure he,c.e.left_inv (c.source hd)⟩

theorem image_compact (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain) :
    IsCompact (c.e.symm '' tsupport a) :=
  ha.image_of_continuousOn (c.e.symm.continuousOn.mono (hs.trans c.target))

theorem compact_pull (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain) :
    HasCompactSupport (c.pull a) :=
  HasCompactSupport.of_support_subset_isCompact (c.image_compact ha hs) (c.support_pull a)

theorem smooth_pull (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain)
    (hd : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (c.pull a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ c.D
  · apply ((c.smooth_density hx).smul (hd.contDiffAt.comp x (c.smooth x hx))).congr_of_eventuallyEq
    filter_upwards [c.opened.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hn : x ∉ c.e.symm '' tsupport a := by
    rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hs hy
    exact hx (by rwa [c.e.left_inv (c.source hz)])
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [(c.image_compact ha hs).isClosed.isOpen_compl.mem_nhds hn] with y hy
  exact by_contra fun h => hy (c.support_pull a h)

def amplitude (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain)
    (hd : ContDiff ℝ ∞ a) : Amp m :=
  (c.compact_pull ha hs).toSchwartzMap (c.smooth_pull ha hs hd)

theorem amplitude_zero (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain)
    (hd : ContDiff ℝ ∞ a) :
    c.amplitude ha hs hd 0 = c.density 0 • a 0 := by
  change c.pull a 0 = _
  rw [pull,indicator_of_mem c.center,c.origin]

end Chart
end BerryTabor.Morse
