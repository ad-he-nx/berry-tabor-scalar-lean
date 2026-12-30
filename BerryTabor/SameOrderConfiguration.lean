module

public import BerryTabor.SameOrderChart

@[expose] public section


/-! # Constructing the local Fourier system for symbols of full momentum order -/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Topology Set Filter Function Manifold Angular
open Rare.Box (Point Label)
open scoped ContDiff


variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}

variable {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

def FullConfiguration (m : Measure M) (π : X → M) (μ : Measure X) (H : X → ℝ)
    (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (d : ℕ) [ChartedSpace (Model d) M] : Prop :=
  Measurable π ∧ ∀ x, ∃ A : Coordinate m π μ d, x ∈ A.image ∧ Nonempty (A.FullChart H P)

namespace FullConfiguration

variable [BorelSpace M] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ,Model d) ∞ M]

theorem localFourier (h : FullConfiguration m π μ H P d)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) : LocalFourier μ H P d := by
  choose D hD hS using h.2
  obtain ⟨s,hc⟩ := isCompact_univ.elim_finite_subcover (fun x => (D x).image)
    (fun x => (D x).open_image) (fun x _ => mem_iUnion.mpr ⟨x,hD x⟩)
  let A (i : ↥s) := D i.val
  let S (i : ↥s) : (A i).FullChart H P := (hS i.val).some
  have hc' : univ ⊆ ⋃ i, (A i).image := by
    intro x hx
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hc hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hu⟩
  obtain ⟨L⟩ := nested_exists (d := d) _ (fun i => (A i).open_image) hc'
  let C : BasePartition m (↥s) d := {
    chart i := (A i).channel (L.test i) (L.supported i)
    square := L.sum }
  let B : Atlas C π μ := {
    measurable := h.1
    chart i := {
      phase := (A i).phase
      momentum := (A i).momentum
      measurable := (A i).momentum_measurable
      base_eq := (A i).base_eq
      mom_eq := (A i).mom_eq
      change := (A i).phase_change }
    cover i := (A i).cover }
  let F : FourierSystem B H P := {
    coordinates := {
      coord i := (A i).toChart
      measurable i := (A i).chart_measurable
      inverse i _ ht := (A i).inverse ht }
    symbol i := (S i).symbol
    same i t ht _ := (S i).same t ht
    local_eq i := (S i).equation ⟨L.test i,L.smooth i,L.supported i⟩ }
  exact F.localFourier hs

end FullConfiguration
end BerryTabor.Toroidal.FourierLocal
