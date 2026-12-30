module

public import BerryTabor.MatchingLocalFourierLift

@[expose] public section


/-!
# Periodizing a Euclidean state supported in a configuration chart

The chosen representative is smooth across all faces, because the
Euclidean support stays in the interior of a single fundamental cell.
-/


noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

open IntegralActions (coord)
open Stationary (E Amp)

variable {d : ℕ}

variable {u : E d → ℂ} {o : Point d}

def rep (o : Point d) (t : Angle d) :=
  (coord d).symm ((measurableEquivPiIoc o t).1)

theorem rep_mem (o : Point d) (t : Angle d) : rep o t ∈ cell o := by
  intro i
  change coord d (rep o t) i ∈ _
  rw [rep,ContinuousLinearEquiv.apply_symm_apply]
  exact (measurableEquivPiIoc o t).2 i

theorem torus_rep (o : Point d) (t : Angle d) : torus (rep o t) = t := by
  rw [torus,rep,ContinuousLinearEquiv.apply_symm_apply]
  exact (measurableEquivPiIoc o).symm_apply_apply t

theorem rep_torus {x : E d} (hx : x ∈ cell o) : rep o (torus x) = x := by
  let y : {p : Point d // ∀ i, p i ∈ Ioc (o i) (o i + 1)} := ⟨coord d x,hx⟩
  have he : torus x = (measurableEquivPiIoc o).symm y := rfl
  rw [rep,he,MeasurableEquiv.apply_symm_apply]
  exact (coord d).symm_apply_apply x

theorem periodize_smooth (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hi : tsupport u ⊆ interior (cell o)) :
    ContDiff ℝ ∞ ((u ∘ rep o) ∘ torus) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : torus x ∈ torus '' tsupport u
  · obtain ⟨y,hy,he⟩ := hx
    let g (z) := z - x + y
    have hg : ContDiff ℝ ∞ g := (contDiff_id.sub contDiff_const).add contDiff_const
    have hy' : g x ∈ interior (cell o) := by simpa [g] using hi hy
    apply (hu.comp hg).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hg.continuous.continuousAt.eventually (isOpen_interior.mem_nhds hy')]
      with z hz
    have hz' : torus (g z) = torus z := by
      have ht (w v : E d) : torus (w+v) = torus w + torus v := by
        rw [torus,map_add,project_add]; rfl
      rw [show g z = (z-x)+y from rfl,ht,he,← ht,sub_add_cancel]
    simp only [Function.comp_apply,← hz',rep_torus (interior_subset hz)]
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [torus_continuous.continuousAt.eventually
    ((hc.image torus_continuous).isClosed.isOpen_compl.mem_nhds hx)] with z hz
  change u (rep o (torus z)) = 0
  exact image_eq_zero_of_notMem_tsupport (fun hn => hz ⟨rep o (torus z),hn,torus_rep _ _⟩)

theorem periodize (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hi : tsupport u ⊆ interior (cell o)) :
    ∃ v : C(Angle d,ℂ), ContDiff ℝ ∞ (v ∘ project) ∧ Lift v u o ∧
      ∀ t, v t = u (rep o t) := by
  have hs : ContDiff ℝ ∞ ((u ∘ rep o) ∘ project) := by
    have he := (periodize_smooth hu hc hi).comp (coord d).symm.contDiff
    simpa only [Function.comp_def,torus,ContinuousLinearEquiv.apply_symm_apply] using he
  have hv := ((project_open d).isQuotientMap (project_continuous d)
    (project_surjective d)).continuous_iff.mpr hs.continuous
  refine ⟨⟨_,hv⟩,hs,fun x => ?_,fun _ => rfl⟩
  by_cases hx : x ∈ cell o
  · rw [indicator_of_mem hx]
    change u x = u (rep o (torus x))
    rw [rep_torus hx]
  rw [indicator_of_notMem hx]
  exact image_eq_zero_of_notMem_tsupport (fun hn => hx (interior_subset (hi hn)))

end BerryTabor.Toroidal.FourierLocal
