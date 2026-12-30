module

public import BerryTabor.MatchingAtlas
public import BerryTabor.SpectralBand

@[expose] public section


/-!
# From a Fourier normal form to a certified set of sites

The analytic inputs to this module are an eigenbasis of the operator, a
family of action charts and their frequency bounds, and a finite-order
normal form with its Gram and symbol estimates. The normal form is supplied
on precisely the sites selected by the divisor test. Every selected label
is required to lie sufficiently far inside the band, as holds on compact
rectangles in the preimage of its interior.

The results below deduce the residual bound, the deletion estimate, and
the `SiteData` required by the spectral transfer. All constants in the
frequency bounds are fixed before the small divisor threshold is chosen.
The Fourier bounds and the conjugation error may depend on the threshold.
-/

noncomputable section

namespace BerryTabor.Matching

open Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One normal form for a retained family, prior to estimating the residual.
The coefficient a is the sum of the off-diagonal terms through order K.
The mode e i k corresponds to shifting the mode of site i by k. -/
structure NormalForm {L : Submodule ℤ V} {J : Type*} {h D M C : ℝ}
    (d : ℕ) (X : Spectrum) (S : SpectralBand) (p : Atlas L X.Label J h D M C)
    (δ A B R : ℝ) where
  interior : ∀ i ∈ p.keep d δ, ∀ y, |X.level i - y| ≤ h ^ (d + 1) → y ∈ S.J
  E : Type
  [normed : NormedAddCommGroup E]
  [ip : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  P : E →ₗ.[ℂ] E
  selfAdjoint : IsSelfAdjoint P
  basis : HilbertBasis S.K ℂ E
  dom : ∀ k, basis k ∈ P.domain
  eigen : ∀ k, P ⟨basis k, dom k⟩ = (S.energy k : ℂ) • basis k
  v : ↥(p.keep d δ) → P.domain
  gram : ‖ContinuousLinearMap.id ℂ _ - gramOperator (fun i => (v i : E))‖ ≤ 3 / 4
  F : Type
  [modelNormed : NormedAddCommGroup F]
  [modelIp : InnerProductSpace ℂ F]
  [modelComplete : CompleteSpace F]
  e : ↥(p.keep d δ) → L → F
  U : ↥(p.keep d δ) → F →ₗ[ℂ] E
  a : ↥(p.keep d δ) → L → ℂ
  rem : ↥(p.keep d δ) → E
  modes : ∀ i k, ‖e i k‖ ≤ 1
  bounded : ∀ i y, ‖U i y‖ ≤ B * ‖y‖
  transfer : ∀ i, (v i : E) = U i (e i 0)
  expansion : ∀ i, P (v i) = U i ((X.level i.val : ℂ) • e i 0 +
      ∑' k, a i k • e i k) + rem i
  support : ∀ i k, a i k ≠ 0 → (k : V) ≠ 0 ∧
    |inner ℝ (k : V) (p.ω (p.chart i.val) (p.action i.val + (h / 2) • (k : V)))| *
      ‖k‖ ^ (d + 2) ≤ 2 * δ
  decay : ∀ i k, ‖a i k‖ * ‖k‖ ^ (((d + 2) + 3) * (3 * d + 4) + ((d + 2) + 1)) ≤ A
  remainder : ∀ i, ‖rem i‖ ≤ R * h ^ (3 * d + 4)

variable [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]

/-- The nonresonant part of a finite normal form meets the matching hypotheses
of the band transfer. Window finiteness follows from the band readout. -/
theorem NormalForm.certifies {J : Type*} {h D M C δ A B R : ℝ} {d : ℕ}
    {X : Spectrum} {S : SpectralBand} {p : Atlas L X.Label J h D M C}
    (q : NormalForm d X S p δ A B R)
    (hd : Module.finrank ℝ V = d) (hh : 0 < h) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcut : C / 2 * h * cutoff (d + 2) h ^ (d + 2 + 2) ≤ δ) :
    CertifiedSites X S (p.keep d δ) (h ^ (d + 1))
      ((B * (A * latticeWeight L (d + 2)) + R) * h ^ (3 * d + 4)) := by
  obtain @⟨hin, E, hn, hi, hc, P, hP, b, hd₀, heig, v, hg, F, fn, fi, fc, e, U,
    a, rem, he, hU, hv, hw, hs, hdcy, hr⟩ := q
  refine ⟨hin, ⟨Quasimodes.mk E P hP b hd₀ heig ?_ v hg ?_⟩⟩
  · intro i
    apply S.labels.finite_toSet.subset
    intro k hk
    exact (S.mem k).mpr (hin i.val i.property _ hk)
  · intro i
    have hτ : Module.finrank ℤ L < d + 2 + 1 := by rw [ZLattice.rank ℝ L, hd]; omega
    exact residual_of_normal_form L (d + 2) (3 * d + 4) hτ hC hh hA hB
      (p.ω (p.chart i.val)) (p.action i.val) (p.lip _) hcut (p.good d δ i)
      (a i) (e i) (U i) (v i : E) (P (v i)) (rem i) (X.level i.val)
      (hs i) (hdcy i) (he i) (hU i) (hv i) (hw i) (hr i)

/-- The threshold is chosen after fixing the chart family and before obtaining
the normal forms. Geometric loss and quasimode matching need no extra
uniformity in the threshold. -/
theorem normal_forms_give_sites (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (d : ℕ) (hd : Module.finrank ℝ V = d) (hd' : 0 < d)
    (J : Type*) [Fintype J] {D M ε : ℝ} (hD : 0 < D) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ {X : ℝ → Spectrum} {S : ℝ → SpectralBand} {mass W A B R C : ℝ},
      0 ≤ A → 0 ≤ B → 0 ≤ C →
      Weyl d X W → mass - W ≤ ε →
      (∀ᶠ h : ℝ in 𝓝[>] 0, ∃ p : Atlas L (X h).Label J h D M C,
        Nonempty (NormalForm d (X h) (S h) p δ A B R)) →
      Nonempty (SiteData d X S mass ε) := by
  classical
  obtain ⟨δ₀, hδ₀, hbound⟩ := eventually_atlas_mass L d hd hd' J hD hM hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hsmall X S mass W A B R C hA hB hC hcount hcover hforms
  let K := B * (A * latticeWeight L (d + 2)) + R
  let good (h : ℝ) (s : Finset (X h).Label) :=
    h ^ d * ((X h).size - (s.card : ℝ)) ≤ ε ∧
      CertifiedSites (X h) (S h) s (h ^ (d + 1)) (K * h ^ (3 * d + 4))
  have hg : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ s, good h s := by
    filter_upwards [hforms, hbound δ hδ hsmall, eventually_midpoint (d + 2) (C / 2) hδ,
      self_mem_nhdsWithin] with h hform hmass hmid hh
    obtain ⟨p, ⟨q⟩⟩ := hform
    exact ⟨p.keep d δ, hmass p, q.certifies hd hh hC hA hB hmid⟩
  let s (h : ℝ) := if he : ∃ t, good h t then he.choose else ∅
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, good h (s h) := by
    filter_upwards [hg] with h he
    simpa only [s, dite_eq_left he] using he.choose_spec
  exact ⟨⟨W, K, s, hcount, hcover, hs.mono (fun _ z => z.1), hs.mono (fun _ z => z.2)⟩⟩

end BerryTabor.Matching
