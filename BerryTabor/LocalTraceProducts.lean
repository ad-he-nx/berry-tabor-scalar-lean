module

public import BerryTabor.LocalTraceEnergy
public import BerryTabor.LeadingSamplePhysical

@[expose] public section


/-! # The energy symbol of the whole chart from its local products -/
noncomputable section
namespace BerryTabor.Polar.ProductPatch
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Canonical.Transport UnitAddTorus
open Rare.Box (Label)

local instance traceMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance traceProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {g : DifferentialRule O r} {p : DifferentialRule O k}
    {tube : Set (Space d) → Set X} {x : Space d} {n : ℝ → lattice d}
    (F : ProductPatch B P S O tube)

def principal (H : Space d → ℝ) : Prop :=
  ∀ x ∈ F.D, ∀ i, (F.atoms i).OnLeaf (F.localRule i) x (H x)

def normalized : Prop :=
  ∀ x ∈ F.D, ∃ n : ℝ → lattice d, Tendsto (fun h => mid F.θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x) ∧
    OrthogonalSample F.physical.sourceMap n

theorem leading (hc : F.principal H) (hu : F.normalized) : F.physical.LeadingSamples H := by
  intro x hx
  obtain ⟨n,hn,ho⟩ := hu x hx
  refine ⟨n,hn,ho,?_⟩
  let z (h : ℝ) := (integerAction d).symm (n h)
  have he (h : ℝ) : n h = integerAction d (z h) := ((integerAction d).apply_symm_apply _).symm
  have hi : Tendsto (fun h => actionPoint F.θ h (z h)) (𝓝[>] 0) (𝓝 x) := by
    refine hn.congr' (Eventually.of_forall fun h => ?_)
    rw [he h]
    simp [mid,actionPoint]
  have hi' (i : Fin F.count) :
      Tendsto (fun h => (F.source i).second F.θ h (mFourierLp 2 (z h)) -
        H x • (F.source i).first F.θ h (mFourierLp 2 (z h))) (𝓝[>] 0) (𝓝 0) :=
    (F.atoms i).product_limit (F.localRule i) (by unfold forwardOrder order; omega) (hc x hx i) hi
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hi' i)
  rw [Finset.sum_const_zero] at ht
  have hz := ht.norm
  rw [norm_zero] at hz
  refine hz.congr' (Eventually.of_forall fun h => ?_)
  dsimp only
  rw [he h,PhysicalPatch.imageMap,PhysicalPatch.sourceMap,Polar.fourier_apply,Polar.fourier_apply]
  simp only [Finset.sum_apply,sum_apply,Finset.sum_sub_distrib]
  rw [← Finset.smul_sum]
  rfl

end BerryTabor.Polar.ProductPatch
