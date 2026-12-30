module

public import BerryTabor.SpanFrameProfiles
public import BerryTabor.SpanFrameMixed
public import BerryTabor.TransportPhysicalTest

@[expose] public section


/-!
# Discharging the physical signed integrals from principal packet spans

The three forward expansions come from the physical patch. Only their
principal Gram normalization, two symbol prescriptions and pointwise
spanning along one moving input at each action are tested.
-/

open Set Filter Topology MeasureTheory
noncomputable section
namespace BerryTabor.Polar.PhysicalPatch
open IntegralActions Symbol Toroidal Angular

variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {g : OpenPrescription O r} {p : OpenPrescription O k}
    {tube : Set (Space d) → Set X}
    (F : PhysicalPatch B P S O tube)

def spans : Prop :=
  PrincipalSpan F.D F.θ (fourier (∑ i, (F.atoms i).first F.θ))
    (fourier (∑ i, (F.atoms i).second F.θ))

theorem means_of_span
    (hu : ∀ x ∈ F.D, F.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x)
    (hf : F.spans) :
    DiagonalTest.meanTest F.D (forwardOrder d)
      (DiagonalTest.schurJet (forwardOrder d) (order d+d)
        F.gram.symbol F.energy.symbol F.square.symbol) := by
  have hA := Canonical.Transport.Limited.sum (fun i => ((F.atoms i).limited F.θ).1)
  have hL := Canonical.Transport.Limited.sum (fun i => ((F.atoms i).limited F.θ).2)
  exact mixed_means_of_span (F.gram.mixed hA hA) (F.energy.mixed hA hL)
    (F.square.mixed hL hL) F.opened hu hf

theorem checks_of_span
    (hu : ∀ x ∈ F.D, F.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x)
    (ha : ∀ x ∈ S, ∀ i < order d, ∀ᶠ y in 𝓝 x,
      F.gram.symbol i () y = modes (rawAmplitude g H 1 i) () y)
    (hc : ∀ x ∈ S, ∀ i < order d, ∀ᶠ y in 𝓝 x,
      F.energy.symbol i () y = modes (rawAmplitude p H H i) () y)
    (hf : F.spans) : F.Checks H g p :=
  ⟨hu,ha,hc,F.means_of_span hu hf⟩

/-- For each action, just one moving outgoing packet needs to lie in a class
closed under lifting its Fourier data and removing its leading profile. -/
def profiles : Prop :=
  ∀ x ∈ F.D, ∃ (n : ℝ → lattice d) (C : ProfileTest F.D F.θ
      (fourier (∑ i, (F.atoms i).first F.θ)) x n),
    (fun t => fourier (∑ i, (F.atoms i).second F.θ) t (e () (n t))) ∈ C.packets

theorem spans_of_profiles
    (hu : ∀ x ∈ F.D, F.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x)
    (hf : F.profiles) : F.spans := by
  have hA := Canonical.Transport.Limited.sum (fun i => ((F.atoms i).limited F.θ).1)
  have he : modes (1 : Space d → Angle d → ℝ) = oneMode d :=
    mode_constant (fun _ => 1)
  apply span_of_profiles F.opened (by unfold forwardOrder order; omega)
    (F.gram.mixed hA hA).rep _ hf
  intro x hx
  rw [hu x hx,he]

theorem checks_of_profiles
    (hu : ∀ x ∈ F.D, F.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x)
    (ha : ∀ x ∈ S, ∀ i < order d, ∀ᶠ y in 𝓝 x,
      F.gram.symbol i () y = modes (rawAmplitude g H 1 i) () y)
    (hc : ∀ x ∈ S, ∀ i < order d, ∀ᶠ y in 𝓝 x,
      F.energy.symbol i () y = modes (rawAmplitude p H H i) () y)
    (hf : F.profiles) : F.Checks H g p :=
  F.checks_of_span hu ha hc (F.spans_of_profiles hu hf)

end BerryTabor.Polar.PhysicalPatch
