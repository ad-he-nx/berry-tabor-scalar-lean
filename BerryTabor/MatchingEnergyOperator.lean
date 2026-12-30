module

public import BerryTabor.MatchingEnergy
public import BerryTabor.MatchingUnitReadout

@[expose] public section


/-!
# Spectral readout of the full torus Fourier multiplier

The operator is defined on the whole Hilbert space with its maximal
domain. Only the readout of its discrete eigenvalues is restricted to
the chosen energy band. Every eigenvalue is counted with its Hilbert
space multiplicity, independently of any choice of enumeration.
-/

noncomputable section

namespace BerryTabor.Batch

open MeasureTheory Set Topology Filter
open Matching (TorusSpace multiplier multiplier_dom multiplier_eigen multiplier_selfAdjoint
  multiplier_finrank eigenspace)
open scoped ContDiff Classical
open Rare.Box (Point Label site partial₀)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n d : ℕ} {a b h : ℝ} {H : Point d → ℝ} {V : PhaseBand}

/-- After trivializing any twist, a real principal symbol acts diagonally
on the ordinary torus Fourier basis. No hypothesis on growth is required. -/
def quantum (H : Point d → ℝ) (u : Point d) (h : ℝ) :
    TorusSpace (Fin d) →ₗ.[ℂ] TorusSpace (Fin d) :=
  multiplier UnitAddTorus.mFourierBasis (fun k => H (site u h k))

theorem quantum_selfAdjoint (H : Point d → ℝ) (u : Point d) (h : ℝ) :
    IsSelfAdjoint (quantum H u h) :=
  multiplier_selfAdjoint _ _

theorem quantum_mode (H : Point d → ℝ) (u : Point d) (h : ℝ) (k : Label d) :
    ∃ hk : UnitAddTorus.mFourierLp 2 k ∈ (quantum H u h).domain,
      quantum H u h ⟨UnitAddTorus.mFourierLp 2 k,hk⟩ =
        (H (site u h k) : ℂ) • UnitAddTorus.mFourierLp 2 k := by
  have he : UnitAddTorus.mFourierBasis k = UnitAddTorus.mFourierLp 2 k := by simp
  rw [← he]
  exact ⟨multiplier_dom _ _ k,multiplier_eigen _ _ k⟩

theorem ambient_multiplicity (Λ : Finset (Label d)) (h : ℝ) (u : Point d)
    (H : Point d → ℝ) (r : ℝ) :
    (ambientSpectrum Λ h u H).multiplicity r =
      (Λ.filter fun k => H (site u h k) = r).card := by
  change (Λ.attach.filter fun i => H (site u h i.val) = r).card = _
  rw [Finset.filter_attach (fun k => H (site u h k) = r),Finset.card_map,Finset.card_attach]

theorem quantum_multiplicity (u : ℝ → Point d) (hh : 0 < h)
    (hb : Bornology.IsBounded (H ⁻¹' Icc a b)) {r : ℝ} (hr : r ∈ Icc a b) :
    (region (H ⁻¹' Icc a b) H u h).multiplicity r =
      Module.finrank ℂ (eigenspace (quantum H (u h) h) r) := by
  rw [region,ambient_multiplicity]
  symm
  apply multiplier_finrank
  intro k
  erw [Finset.mem_filter]
  exact and_iff_right_of_imp fun hk => (mem_ambient hb hh).mpr (by
    change H (site (u h) h k) ∈ Icc a b
    rwa [hk])

/-- An arbitrary enumeration of the spectrum in the closed physical band. -/
def QuantumReadout (H : Point d → ℝ) (u : ℝ → Point d) (a b : ℝ) (Y : ℝ → Spectrum) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), (∀ i, (Y h).level i ∈ Icc a b) ∧
    ∀ r ∈ Icc a b, (Y h).multiplicity r =
      Module.finrank ℂ (eigenspace (quantum H (u h) h) r)

theorem region_readout (u : ℝ → Point d) (hb : Bornology.IsBounded (H ⁻¹' Icc a b)) :
    QuantumReadout H u a b (region (H ⁻¹' Icc a b) H u) := by
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact ⟨fun i => (mem_ambient hb hh).mp i.property, fun _ hr => quantum_multiplicity u hh hb hr⟩

theorem QuantumReadout.law_eq {u : ℝ → Point d} {Y Z : ℝ → Spectrum}
    (hy : QuantumReadout H u a b Y) (hz : QuantumReadout H u a b Z) (V : PhaseBand) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), V.law (Y h) (h^d) = V.law (Z h) (h^d) := by
  filter_upwards [hy,hz] with h hh ht
  apply V.law_eq
  intro r
  by_cases hr : r ∈ Icc a b
  · exact (hh.2 r hr).trans (ht.2 r hr).symm
  have hn (X : Spectrum) (hi : ∀ i, X.level i ∈ Icc a b) : X.multiplicity r = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi'
    exact hr ((Finset.mem_filter.mp hi').2 ▸ hi i)
  exact (hn _ hh.1).trans (hn _ ht.1).symm

theorem quantum_poisson {H : Point (n+2) → ℝ} (hf : ContDiff ℝ ∞ H)
    (hne : ∀ᵐ x ∂volume, partial₀ H x ≠ 0) (hs : AllFrames H) (hab : a ≤ b)
    (hb : IsCompact (H ⁻¹' Icc a b)) (hp : 0 < volume.real (H ⁻¹' Icc a b))
    (offset : ℝ) (u : ℝ → Point (n+2)) {Y : ℝ → Spectrum}
    (hy : QuantumReadout H u a b Y) :
    Tendsto (fun h => (energyBand H hf.continuous hab hb hp offset).law
      (Y h) (h^(n+2))) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) :=
  (energy_poisson hf hne hs hab hb hp offset u).congr'
    ((region_readout u hb.isBounded).law_eq hy _)

end BerryTabor.Batch
