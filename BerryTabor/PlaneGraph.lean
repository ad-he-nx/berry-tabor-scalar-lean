module

public import BerryTabor.PlaneSynthesis
public import BerryTabor.PlaneError

@[expose] public section


/-!
# Integrating the closed graph of the physical operator
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d : ℕ} {a : Left.Data d → ℂ}

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

theorem integrate_graph {P : Y →ₗ.[ℂ] Y} (hc : P.IsClosed)
    {f g : E d → Y} (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable f) (hj : Integrable g) (ht : ∀ s, (f s,g s) ∈ P.graph) :
    (∫ s, f s, ∫ s, g s) ∈ P.graph := by
  let : CompleteSpace P.graph :=
    (show IsClosed (P.graph : Set (Y × Y)) from hc).isComplete.completeSpace_coe
  let a (s : E d) : P.graph := ⟨(f s,g s),ht s⟩
  have ha : Continuous a := (hf.prodMk hg).subtype_mk ht
  have hi' : Integrable a :=
    (hi.prodMk hj).mono ha.aestronglyMeasurable (.of_forall fun _ => le_rfl)
  rw [← integral_pair hi hj]
  change (∫ s, P.graph.subtypeL (a s)) ∈ P.graph
  rw [P.graph.subtypeL.integral_comp_comm hi']
  exact (∫ s, a s).property

variable {b : Left.Data d → ℂ}
  (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
  (hb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b)
  {h : ℝ} (hh : 0 < h)

theorem graph_action {P : Y →ₗ.[ℂ] Y} (hc : P.IsClosed)
    (T : PhysicalSpace d →L[ℂ] Y) {r : E d → Y} (hr : MemLp r 2 volume)
    (cr : Continuous r)
    (ht : ∀ s, (T (vector ha ka hh s),T (vector hb kb hh s) + r s) ∈ P.graph)
    (u : Amp d) {v w : E d → ℂ} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (he : ∀ x, Left.action a h x u = v x) (hf : ∀ x, Left.action b h x u = w x) :
    (T (hv.toLp v),T (hw.toLp w) + residual hr (u.toLp 2)) ∈ P.graph := by
  have ih := integrable_term ha ka hh u
  have ij := integrable_term hb kb hh u
  have ir : Integrable (fun s => (𝓕 u) s • r s) := by
    refine (integrable_error hr ((𝓕 u).toLp 2)).congr ?_
    filter_upwards [(𝓕 u).coeFn_toLp (p := 2) (by norm_num)] with s hs
    rw [hs]
  rw [← synthesis ha ka hh u hv he,← synthesis hb kb hh u hw hf,residual_apply,
    ← T.integral_comp_comm ih,← T.integral_comp_comm ij,← integral_add (T.integrable_comp ij) ir]
  apply integrate_graph hc (T.continuous.comp (continuous_term ha ka hh u))
    ((T.continuous.comp (continuous_term hb kb hh u)).add ((𝓕 u).continuous.smul cr))
    (T.integrable_comp ih) ((T.integrable_comp ij).add ir)
  intro s
  change (T ((𝓕 u) s • _), T ((𝓕 u) s • _) + (𝓕 u) s • r s) ∈ P.graph
  rw [map_smul,map_smul,← smul_add]
  exact P.graph.smul_mem _ (ht s)

end BerryTabor.Canonical.Transport.Plane
