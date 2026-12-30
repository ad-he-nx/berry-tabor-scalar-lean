module

public import BerryTabor.LeadingSample
public import BerryTabor.SymbolJetPatch

@[expose] public section


/-!
# Physical principal symbols from one moving input per action

The weak orthogonality test on the source and the zeroth order norm
estimate on its image directly supply the first two chart tests.
-/
open Set Filter Topology MeasureTheory
noncomputable section
namespace BerryTabor.Polar.PhysicalPatch
open IntegralActions Symbol Toroidal Angular

variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {g : DifferentialRule O r} {p : DifferentialRule O k}
    {tube : Set (Space d) → Set X} {x : Space d} {n : ℝ → lattice d}
    (F : PhysicalPatch B P S O tube)

def sourceMap : Map (State d) (Lp ℂ 2 m) := fourier (∑ i, (F.atoms i).first F.θ)
def imageMap : Map (State d) (Lp ℂ 2 m) := fourier (∑ i, (F.atoms i).second F.θ)

theorem gram_expansion :
    RapidModes.Represents F.θ (forwardOrder d) (pair F.sourceMap F.sourceMap) F.gram.symbol := by
  have hA := Canonical.Transport.Limited.sum (fun i => ((F.atoms i).limited F.θ).1)
  exact (F.gram.mixed hA hA).rep

theorem energy_expansion :
    RapidModes.Represents F.θ (forwardOrder d) (pair F.sourceMap F.imageMap) F.energy.symbol := by
  have hA := Canonical.Transport.Limited.sum (fun i => ((F.atoms i).limited F.θ).1)
  have hL := Canonical.Transport.Limited.sum (fun i => ((F.atoms i).limited F.θ).2)
  exact (F.energy.mixed hA hL).rep

theorem gram_of_orthogonal
    (hn : Tendsto (fun h => mid F.θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x))
    (hg : OrthogonalSample F.sourceMap n) :
    F.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x :=
  gram_of_sample F.gram_expansion (by unfold forwardOrder order; omega) hn hg

theorem energy_of_residual
    (hn : Tendsto (fun h => mid F.θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x))
    (hu : F.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x)
    (hr : EnergySample F.sourceMap F.imageMap n (H x)) :
    F.energy.symbol 0 () x = modes (fun y _ => H y) () x :=
  energy_of_sample F.gram_expansion F.energy_expansion
    (by unfold forwardOrder order; omega) hn hu hr

def LeadingSamples (H : Space d → ℝ) : Prop :=
  ∀ x ∈ F.D, ∃ n : ℝ → lattice d, Tendsto (fun h => mid F.θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x) ∧
    OrthogonalSample F.sourceMap n ∧ EnergySample F.sourceMap F.imageMap n (H x)

theorem leading_of_samples (ht : F.LeadingSamples H) (hx : x ∈ F.D) :
    F.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x ∧
    F.energy.symbol 0 () x = modes (fun y _ => H y) () x := by
  obtain ⟨n,hn,hg,hr⟩ := ht x hx
  have hu := F.gram_of_orthogonal hn hg
  exact ⟨hu,F.energy_of_residual hn hu hr⟩

theorem tests_of_samples (ht : F.LeadingSamples H)
    (ha : ∀ x ∈ S, ∀ i, 0 < i → i < order d → ∀ᶠ y in 𝓝 x,
      F.gram.symbol i () y = modes (g.term i H) () y)
    (hc : ∀ x ∈ S, ∀ i, 0 < i → i < order d → ∀ᶠ y in 𝓝 x,
      F.energy.symbol i () y = modes (p.term i H) () y)
    (hf : F.spans) : F.Tests H g p := by
  refine ⟨fun _ hx => (F.leading_of_samples ht hx).1,?_,ha,hc,hf⟩
  intro x hx
  filter_upwards [F.opened.mem_nhds (F.collar hx)] with y hy
  exact (F.leading_of_samples ht hy).2

end BerryTabor.Polar.PhysicalPatch
