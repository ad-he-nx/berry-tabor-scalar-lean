module

public import BerryTabor.RephaseCoordinates

@[expose] public section


/-!
# Moving the origin of the actions

A translation in the action component has derivative the identity.
On any smaller open action range this gives the same lifted physical
map after translation, including its tautological form.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D D' : Set (E d)}
    {A : ActionCoordinates P D} {v : E d}

def movedBase (hs : ∀ a ∈ D', a + v ∈ D) (u : Base D') : Base D :=
  ⟨(u.val.1,u.val.2 + v),mem_univ _,hs _ u.property.2⟩

def movedCover (hs : ∀ a ∈ D', a + v ∈ D) (x : Cover D') : Cover D :=
  ⟨x.val + (0,v),mem_univ _,hs _ x.property.2⟩

theorem moved_projection (hs : ∀ a ∈ D', a + v ∈ D) (x : Cover D') :
    movedBase hs (projectBase x) = projectBase (movedCover hs x) := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  change Angular.project (coord d x.val.1) = Angular.project (coord d (x.val.1 + 0))
  rw [add_zero]

theorem moved_germ (ho : IsOpen D') (hs : ∀ a ∈ D', a + v ∈ D)
    (a : Base D → E d) (x : Cover D') :
    onCover (a ∘ movedBase hs) =ᶠ[𝓝 x.val] fun z => onCover a (z + (0,v)) := by
  filter_upwards [(isOpen_univ.prod ho).eventually_mem x.property] with y hy
  let z : Cover D' := ⟨y,hy⟩
  change onCover _ z.val = onCover _ (movedCover hs z).val
  rw [onCover_apply,onCover_apply,Function.comp_apply,moved_projection]

theorem moved_smooth (ho : IsOpen D') (hs : ∀ a ∈ D', a + v ∈ D)
    (a : Base D → E d) (x : Cover D')
    (ha : ContDiffAt ℝ ∞ (onCover a) (movedCover hs x).val) :
    ContDiffAt ℝ ∞ (onCover (a ∘ movedBase hs)) x.val ∧
    fderiv ℝ (onCover (a ∘ movedBase hs)) x.val = fderiv ℝ (onCover a) (movedCover hs x).val := by
  let f (z : E d × E d) := z + (0,v)
  have hc : ContDiff ℝ ∞ f := contDiff_id.add contDiff_const
  have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ _) x.val :=
    (hasFDerivAt_id x.val).add_const _
  have he : onCover (a ∘ movedBase hs) =ᶠ[𝓝 x.val] onCover a ∘ f := moved_germ ho hs a x
  refine ⟨(ha.comp x.val hc.contDiffAt).congr_of_eventuallyEq he,?_⟩
  rw [he.fderiv_eq,((ha.differentiableAt (by simp)).hasFDerivAt.comp x.val hd).fderiv]
  rfl

def moved (A : ActionCoordinates P D) (ho : IsOpen D') (hs : ∀ a ∈ D', a + v ∈ D) :
    ActionCoordinates P D' where
  opened := ho
  phase := A.phase ∘ movedBase hs
  injective := A.injective.comp (by
    intro x y he
    have hh := congrArg (fun z : Base D => z.val) he
    have hf := congrArg Prod.fst hh
    have hp : x.val.2 + v = y.val.2 + v := congrArg Prod.snd hh
    exact Subtype.ext (Prod.ext hf (add_right_cancel hp)))
  continuous := A.continuous.comp (show Continuous (movedBase hs) from
    (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.add continuous_const)).subtype_mk _)
  canonical i x hx := by
    have hu : A.base (projectBase (movedCover hs x)) ∈ (P.chart i).e.source := by
      rw [← moved_projection]
      exact hx
    have hc := A.canonical i (movedCover hs x) hu
    obtain ⟨hq,he⟩ := moved_smooth ho hs _ x hc.1
    obtain ⟨hp,he'⟩ := moved_smooth ho hs _ x hc.2.1
    refine ⟨hq,hp,?_⟩
    exact he.symm ▸ he'.symm ▸ hc.2.2

end BerryTabor.Canonical.Unity.ActionCoordinates
