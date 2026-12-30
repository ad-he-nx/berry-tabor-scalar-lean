module

public import BerryTabor.RephaseFootprint

@[expose] public section


/-! # Smooth principal profiles of all calibrated site columns -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport Transport.Rephase Angular
open scoped ContDiff
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}

namespace Site

variable (L : Site c S) (a : L.W.Column)

open scoped Classical in
def upstairs (x : E d × E d) : ℂ :=
  if x ∈ L.chart.piece.source then a.a (L.location x) / L.factor (L.proj x) else 0

def profileValue := L.upstairs a ∘ sectionAt L.origin

theorem upstairs_support : tsupport (L.upstairs a) ⊆ footprint L a := by
  apply closure_minimal _ (footprint_compact L a).isClosed
  intro x hx
  by_cases hu : x ∈ L.chart.piece.source
  · exact ⟨hu,subset_closure (fun hz => hx (by simp [upstairs,hu,hz]))⟩
  · exact (hx (by simp [upstairs,hu])).elim

theorem upstairs_smooth : ContDiff ℝ ∞ (L.upstairs a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ L.chart.piece.source
  · have hc : ContDiffAt ℝ ∞ L.location x := by
      obtain ⟨u,hu,rfl⟩ := hx
      have hh := (L.G.good u hu).1.2.1
      exact contDiffAt_const.prodMk (hh.1.prodMk ((hh.1.add ((contDiffAt_const (c := L.chart.t)).smul hh.2.1)).prodMk contDiffAt_id.snd))
    have hp : ContDiffAt ℝ ∞ L.proj x := hc.snd.snd
    apply ((a.smooth.contDiffAt.comp x hc).mul
      ((L.factor_smooth.contDiffAt.comp x hp).inv (factor_ne hx))).congr_of_eventuallyEq
    filter_upwards [L.chart.piece.source_open.mem_nhds hx] with y hy
    simp [upstairs,hy,div_eq_mul_inv]
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(footprint_compact L a).isClosed.isOpen_compl.mem_nhds
      (show x ∉ footprint L a from fun h => hx h.1)] with y hy
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (L.upstairs_support a h))

theorem has_profile : L.Profile a (L.profileValue a) where
  graph x hx := by
    change a.a (L.location x) = _
    simp [profileValue,section_down _ (L.cell_origin hx),upstairs,hx,mul_div_cancel₀ _ (factor_ne hx)]
  active x hx hn := by
    have hu : sectionAt L.origin (down x) ∈ footprint L a :=
      L.upstairs_support a (subset_closure hn)
    obtain ⟨k,hk⟩ := (down_eq hx (L.inside hu.1)).mp (down_section _ _)
    exact ⟨k,by rw [← hk]; exact hu.1⟩

def component (f : ℂ →L[ℝ] ℝ) : Weight d where
  origin := L.origin
  f := f ∘ L.upstairs a
  smooth := f.contDiff.comp (L.upstairs_smooth a)
  compact := (footprint_compact L a).of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_comp_subset (map_zero f) _).trans (L.upstairs_support a))
  inside x hx := nearBox_cell _ (L.narrow x
    (L.upstairs_support a (tsupport_comp_subset (map_zero f) _ hx)).1)

theorem profile_smooth : ContDiff ℝ ∞ (L.profileValue a ∘ down) := by
  let f := (L.component a Complex.reCLM).periodic
  let g := (L.component a Complex.imCLM).periodic
  have he : L.profileValue a ∘ down = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I :=
    funext fun _ => (Complex.re_add_im _).symm
  rw [he]
  exact (Complex.ofRealCLM.contDiff.comp (L.component a _).smooth_periodic).add
    ((Complex.ofRealCLM.contDiff.comp (L.component a _).smooth_periodic).mul contDiff_const)

end Site
end BerryTabor.Canonical.Unity
