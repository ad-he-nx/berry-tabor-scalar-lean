module

public import BerryTabor.UnityPhysical

@[expose] public section


/-!
# The Liouville form before subdivision

The integral of the physical tautological form along a lifted cycle can be
specified before choosing any cutoffs. Independence of the configuration
chart follows from the chain rule and the cotangent transformation law.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

open Calibration Maslov Maslov.Geometry IntegralActions
open Rare.Box (Label)
open scoped RealInnerProductSpace
variable {P : CotangentAtlas m d X I} {D : Set (E d)}


namespace ActionCoordinates
variable (A : ActionCoordinates P D)

def localForm (i : I) (y : E d × E d) : E d × E d →L[ℝ] ℝ :=
  (innerSL ℝ (A.p i y)).comp (fderiv ℝ (A.q i) y)

open Classical in
def tautological (y : E d × E d) : E d × E d →L[ℝ] ℝ :=
  if hy : y ∈ univ ×ˢ D then
    A.localForm (P.cover (A.base (projectBase ⟨y,hy⟩))).choose y
  else 0

variable {i j : I} {x : Cover D}

theorem near_base {U : Set M} (ho : IsOpen U) (hu : A.base (projectBase x) ∈ U) :
    ∀ᶠ y in 𝓝 x.val, ∃ hy : y ∈ univ ×ˢ D, A.base (projectBase ⟨y,hy⟩) ∈ U := by
  have he := (isOpen_univ.prod A.opened).isOpenMap_subtype_val _
    ((ho.preimage A.continuous).preimage projectBase_continuous)
  filter_upwards [he.eventually_mem (show x.val ∈ _ from ⟨x,hu,rfl⟩)] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨z.property,hz⟩

theorem momentum_change (hi : A.base (projectBase x) ∈ (P.chart i).e.source)
    (hj : A.base (projectBase x) ∈ (P.chart j).e.source) :
    covector ((P.chart i).into (P.chart j)) (A.q i x.val) (A.p j x.val) = A.p i x.val := by
  have he := P.covariant i j _ ((P.chart i).mem_into (P.chart j) hi hj)
    (P.momentum j (A.phase (projectBase x)))
  rw [(P.chart i).into_from (P.chart j) hi] at he
  have he' := he.trans (P.inverse j _ hj)
  rw [A.position,A.momentum,A.momentum]
  exact ((P.mom i _ ((P.chart i).e.map_source hi) _).symm.trans (congrArg (P.momentum i) he'))

theorem local_eq (hi : A.base (projectBase x) ∈ (P.chart i).e.source)
    (hj : A.base (projectBase x) ∈ (P.chart j).e.source) :
    A.localForm j x.val = A.localForm i x.val := by
  let f := (P.chart i).into (P.chart j)
  have he : A.q j =ᶠ[𝓝 x.val] f ∘ A.q i := by
    filter_upwards [A.near_base (P.chart i).e.open_source hi] with y hy
    obtain ⟨hm,hk⟩ := hy
    change A.q j (⟨y,hm⟩ : Cover D).val = f (A.q i (⟨y,hm⟩ : Cover D).val)
    rw [A.position,A.position]
    exact ((P.chart i).into_from (P.chart j) hk).symm
  have hf : ContDiffAt ℝ ∞ f (A.q i x.val) := by
    rw [A.position]
    exact (P.chart i).into_smooth (P.chart j) ((P.chart i).mem_into (P.chart j) hi hj)
  have hq : ContDiffAt ℝ ∞ (A.q i) x.val := (A.canonical i x hi).1
  have hd := ((hf.differentiableAt (by simp)).hasFDerivAt.comp x.val
    (hq.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he
  apply ContinuousLinearMap.ext
  intro v
  change ⟪A.p j x.val, fderiv ℝ (A.q j) x.val v⟫ =
    ⟪A.p i x.val, fderiv ℝ (A.q i) x.val v⟫
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,← covector_apply,A.momentum_change hi hj]

theorem tautological_eq (hi : A.base (projectBase x) ∈ (P.chart i).e.source) :
    A.tautological x.val = A.localForm i x.val := by
  rw [tautological,dite_eq_left x.property]
  exact A.local_eq hi (P.cover _).choose_spec

end ActionCoordinates
end BerryTabor.Canonical.Unity
