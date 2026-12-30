module

public import BerryTabor.RephaseExact

@[expose] public section


/-!
# Weighted transport of smooth compact amplitudes

Only smoothness on the actual chart domains is required. Extension by
zero is valid because the support stays in the chart interior.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ}

abbrev Map (d : ℕ) := OpenPartialHomeomorph (E d) (E d)

/-- Local configuration map, including the half-density weight. -/
structure Base (F : E d → E d) (w : E d → ℂ) where
  e : Map d
  agrees : EqOn e F e.source
  inverse : ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y
  smooth : ∀ x ∈ e.source, ContDiffAt ℝ ∞ w x
  unit : ∀ x ∈ e.source, w x ≠ 0

def chart (e : Map d) : OpenPartialHomeomorph (Input d) (Input d) :=
  (OpenPartialHomeomorph.refl ℝ).prod (e.prod (OpenPartialHomeomorph.refl (E d × E d)))

def move (e : Map d) (w : E d → ℂ) (A : Input d → ℂ) :=
  (chart e).source.indicator fun u => w u.2.1 * A (chart e u)

variable {e : Map d} {F : E d → E d} {w : E d → ℂ} {A : Input d → ℂ}

theorem chart_source {u : Input d} : u ∈ (chart e).source ↔ u.2.1 ∈ e.source :=
  ⟨fun h => h.2.1,fun h => ⟨mem_univ _,h,mem_univ _⟩⟩

theorem chart_target {u : Input d} : u ∈ (chart e).target ↔ u.2.1 ∈ e.target :=
  ⟨fun h => h.2.1,fun h => ⟨mem_univ _,h,mem_univ _⟩⟩

theorem chart_symm (e : Map d) : chart e.symm = (chart e).symm := by
  simp only [chart,OpenPartialHomeomorph.prod_symm,OpenPartialHomeomorph.refl_symm]

theorem chart_apply (e : Map d) (u : Input d) :
    chart e u = (u.1,e u.2.1,u.2.2) := rfl

theorem move_inside {u : Input d} (hu : u.2.1 ∈ e.source) :
    move e w A u = w u.2.1 * A (u.1,e u.2.1,u.2.2) :=
  indicator_of_mem (chart_source.mpr hu) _

theorem move_outside {u : Input d} (hu : u.2.1 ∉ e.source) :
    move e w A u = 0 := indicator_of_notMem (fun h => hu (chart_source.mp h)) _

theorem move_regular
    (he : ∀ x ∈ e.source, ContDiffAt ℝ ∞ e x)
    (hw : ∀ x ∈ e.source, ContDiffAt ℝ ∞ w x)
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (hi : tsupport A ⊆ (chart e).target) :
    ContDiff ℝ ∞ (move e w A) ∧ HasCompactSupport (move e w A) ∧
      tsupport (move e w A) ⊆ (chart e).symm '' tsupport A := by
  have hk : IsCompact ((chart e).symm '' tsupport A) :=
    hc.image_of_continuousOn ((chart e).symm.continuousOn.mono hi)
  have hs : tsupport (move e w A) ⊆ (chart e).symm '' tsupport A := by
    refine closure_minimal ?_ hk.isClosed
    intro u hu
    have hm : u.2.1 ∈ e.source := by_contra fun hn => hu (move_outside hn)
    refine ⟨chart e u,subset_closure ?_,(chart e).left_inv (chart_source.mpr hm)⟩
    exact right_ne_zero_of_mul (show w u.2.1 * A (chart e u) ≠ 0 by
      rw [chart_apply,← show move e w A u = _ from move_inside hm]; exact hu)
  refine ⟨?_,hk.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases h : u ∈ (chart e).source
  · have hx := chart_source.mp h
    have he' : ContDiffAt ℝ ∞ (chart e) u :=
      contDiffAt_fst.prodMk (((he _ hx).comp u contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
    apply (((hw _ hx).comp u contDiffAt_snd.fst).mul
      (hA.contDiffAt.comp u he')).congr_of_eventuallyEq
    filter_upwards [(chart e).open_source.mem_nhds h] with z hz
    exact indicator_of_mem hz _
  have hn : u ∉ tsupport (move e w A) := by
    intro hv
    obtain ⟨v,hv2,rfl⟩ := hs hv
    exact h ((chart e).map_target (hi hv2))
  exact contDiffAt_const.congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hn)

namespace Base
variable (B : Base F w)

theorem direct (hf : ContDiff ℝ ∞ F) :
    ∀ x ∈ B.e.source, ContDiffAt ℝ ∞ B.e x := by
  intro x hx
  apply hf.contDiffAt.congr_of_eventuallyEq
  filter_upwards [B.e.open_source.mem_nhds hx] with y hy
  exact B.agrees hy

def back (y : E d) := (w (B.e.symm y))⁻¹

theorem back_smooth : ∀ y ∈ B.e.target, ContDiffAt ℝ ∞ B.back y := by
  intro y hy
  exact ((B.smooth _ (B.e.map_target hy)).comp y (B.inverse y hy)).inv
    (B.unit _ (B.e.map_target hy))

end Base
end BerryTabor.Canonical.Transport.Rephase
