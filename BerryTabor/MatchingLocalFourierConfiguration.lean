module

public import BerryTabor.MatchingLocalFourierWeak
public import BerryTabor.MatchingLocalFourierLiouville

@[expose] public section


/-!
# Poisson theorem with weak physical chart equations

The measured configuration is a closed manifold. Each point admits a
coordinate patch in which the physical operator has the tested left
Fourier expansion. The finite family of charts, nested cutoffs, Fourier
frame, domain estimates, compact graph and upper spectral count are
all constructed in the proof.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Topology Set Filter Function Manifold Angular
open Rare.Box (Point Label)
open scoped ContDiff


variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}

variable {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

def Configuration (m : Measure M) (π : X → M) (μ : Measure X) (H : X → ℝ)
    (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (d : ℕ) [ChartedSpace (Model d) M] : Prop :=
  Measurable π ∧ ∀ x, ∃ A : Coordinate m π μ d, x ∈ A.image ∧ Nonempty (A.WeakChart H P)

namespace Configuration

variable [BorelSpace M] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ,Model d) ∞ M]

theorem localFourier (h : Configuration m π μ H P d)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) : LocalFourier μ H P d := by
  choose D hD hS using h.2
  obtain ⟨s,hc⟩ := isCompact_univ.elim_finite_subcover (fun x => (D x).image)
    (fun x => (D x).open_image) (fun x _ => mem_iUnion.mpr ⟨x,hD x⟩)
  let A (i : ↥s) := D i.val
  let S (i : ↥s) : (A i).WeakChart H P := (hS i.val).some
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

end Configuration
end BerryTabor.Toroidal.FourierLocal

namespace BerryTabor.Liouville

open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Toroidal Toroidal.FourierLocal
open scoped ContDiff ENNReal

variable {b n : ℕ} {ι : Type*} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X] [Nonempty ι]
    (A : Liouville μ W ι b (n+2)) [IsLocallyFiniteMeasure μ]
    {k : ι × X → ℕ}
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (k j))
    {M : Type} [TopologicalSpace M] [ChartedSpace (Model (n+2)) M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,Model (n+2)) ∞ M] (m : Measure M) (π : X → M)

theorem poisson_configuration (ha : A.Affine) :
    Prevalent A.foliation.atlas.vary (fun f =>
      A.Regular f.val ∧
      ((∀ t, IsCompact (f.val ⁻¹' Iic t)) → ∀ P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
        (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) →
        Configuration m π μ f.val P (n+2) →
        (∀ a c, PhaseWindow μ f.val a c → f.val ⁻¹' Icc a c ⊆ W →
          Nonempty (A.foliation.OpenQuantization p (A.foliation.atlas.encode f) P a c)) →
          Prediction μ W f.val P (n+2))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.poisson p (Lp ℂ 2 m) ha
  refine ⟨D,hD,fun f hf => ⟨(hp f hf).1,?_⟩,hk⟩
  intro hc P hs hS hq
  apply (hp f hf).2 hc
  apply LocalFourier.upperInputs
  · rw [PhaseAtlas.encode_energy]
    exact hS.localFourier hs
  · rwa [PhaseAtlas.encode_energy]
  · rwa [PhaseAtlas.encode_energy]

end BerryTabor.Liouville
