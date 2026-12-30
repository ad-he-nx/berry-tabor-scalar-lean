module

public import BerryTabor.LocalTraceProducts
public import BerryTabor.LocalPerturbSpan
public import BerryTabor.LocalDecomposition

@[expose] public section


/-! # Eliminating the true energy columns from the finite tests -/
noncomputable section
namespace BerryTabor.Polar.ProductPatch
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Canonical.Transport UnitAddTorus
open Rare.Box (Label)

local instance exactColMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance exactColProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {g : DifferentialRule O r} {p : DifferentialRule O k}
    {tube : Set (Space d) → Set X} {x : Space d} {n : ℝ → lattice d}
    (F : ProductPatch B P S O tube)

def inputMap := ∑ i, (F.source i).first F.θ
def modelMap := ∑ i, (F.target i).first F.θ
def outputMap := ∑ i, (F.source i).second F.θ

theorem input_limited : Limited F.θ F.inputMap :=
  Limited.sum (fun i => ((F.source i).limited F.θ).1)

theorem output_limited : Limited F.θ F.outputMap :=
  Limited.sum (fun i => ((F.source i).limited F.θ).2)

theorem gram_series {j : ℕ} {a : Fin j → Term d}
    (h : Decomposition (forwardOrder d) F.θ (tested F.inputMap F.inputMap) a) :
    F.physical.gram.symbol = Decomposition.series (forwardOrder d) a :=
  h.unique F.physical.gram F.input_limited F.input_limited

theorem energy_series {j : ℕ} {a : Fin j → Term d}
    (h : Decomposition (forwardOrder d) F.θ (tested F.inputMap F.modelMap) a) :
    F.physical.energy.symbol = Decomposition.series (forwardOrder d) a := by
  have ha : small 0 F.inputMap :=
    (F.physical.gram.mixed F.input_limited F.input_limited).bound
  have hh : Decomposition (forwardOrder d) F.θ (tested F.inputMap F.outputMap) a :=
    h.change_right ha (Atom.product_sum F.atoms F.localRule F.θ)
  exact hh.unique F.physical.energy F.input_limited F.output_limited

def modelSpan : Prop :=
  PrincipalSpan F.D F.θ (fourier F.inputMap) (fourier F.modelMap)

theorem span_transfer (h : F.modelSpan) :
    SampleSpan (order d+d) F.D F.θ F.physical.sourceMap F.physical.imageMap := by
  apply (PrincipalSpan.sample h F.opened (order d+d)).perturb
    (N := forwardOrder d+loss d) (by unfold forwardOrder; omega)
  obtain ⟨K,hK,ht⟩ := Atom.product_sum F.atoms F.localRule F.θ
  refine ⟨K,hK,?_⟩
  filter_upwards [ht] with t hh v
  obtain ⟨z,rfl⟩ := (integerAction d).surjective v
  change ‖fourier F.outputMap t _ - fourier F.modelMap t _‖ ≤ _
  rw [Polar.fourier_apply,Polar.fourier_apply]
  exact hh z

theorem normalized_of_unit (h : F.modelSpan)
    (hu : ∀ x ∈ F.D, F.physical.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x) :
    F.normalized := by
  intro x hx
  obtain ⟨n,hn,_⟩ := h x hx
  refine ⟨n,hn,fun k => ?_⟩
  have ht := leading_pair_limit F.physical.gram_expansion
    (by unfold forwardOrder order; omega) (x := x) (n := n) hn k
  have he : modes (1 : Space d → Angle d → ℝ) = oneMode d := mode_constant (fun _ => 1)
  rw [hu x hx,he] at ht
  by_cases hk : k = 0
  · simpa [hk,oneMode,Symbol.principal] using ht
  have hv : (k : Space d) ≠ 0 := fun h => hk (Subtype.ext h)
  simpa [hk,hv,oneMode,Symbol.principal] using ht

end BerryTabor.Polar.ProductPatch
