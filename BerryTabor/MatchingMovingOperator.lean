module

public import BerryTabor.MatchingMoving
public import BerryTabor.BatchSupported
public import BerryTabor.MovingSupported

@[expose] public section


/-!
# Shifted real Fourier multipliers with lower order corrections

Every positive-h operator uses its actual h-dependent symbol. The limiting
unfolding is computed from its principal part. A perturbation region W
only needs to contain the principal energy band.
-/

noncomputable section

namespace BerryTabor.Batch

open Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)

namespace Moving

variable {n d : ℕ} {a b : ℝ} {K W : Set (Point d)} {P : ℝ → Point d → ℝ}

theorem On.frames (hs : On W P) (hf : ContDiff ℝ ∞ (P 0)) : OnFrames W P :=
  fun m L F hL hr hd hw hp u => physical_rational F (Rat.cast_pos.mpr hL) hf hp
    (hs m L F hL hr hd hw) u

/-- The operator can depend on h through both its shift and its symbol. -/
def Readout (P : ℝ → Point d → ℝ) (u : ℝ → Point d) (a b : ℝ) (Y : ℝ → Spectrum) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), (∀ i, (Y h).level i ∈ Icc a b) ∧
    ∀ r ∈ Icc a b, (Y h).multiplicity r =
      Module.finrank ℂ (Matching.eigenspace (quantum (P h) (u h) h) r)

theorem spectrum_readout (u : ℝ → Point d)
    (hD : ∀ᶠ h : ℝ in 𝓝[>] 0, Bornology.IsBounded (P h ⁻¹' Icc a b)) :
    Readout P u a b (spectrum P u a b) := by
  filter_upwards [self_mem_nhdsWithin,hD] with h hh hb
  exact ⟨fun i => (mem_ambient hb hh).mp i.property, fun _ hr => quantum_multiplicity u hh hb hr⟩
theorem Readout.law_eq {u : ℝ → Point d} {Y Z : ℝ → Spectrum}
    (hy : Readout P u a b Y) (hz : Readout P u a b Z) (V : PhaseBand) :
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

theorem quantum_poisson {P : ℝ → Point (n+2) → ℝ} {K W : Set (Point (n+2))}
    (hf : ContDiff ℝ ∞ (Function.uncurry P))
    (hne : ∀ᵐ x ∂volume.restrict W, partial₀ (P 0) x ≠ 0) (hs : OnFrames W P)
    (hab : a ≤ b) (hb : IsCompact (P 0 ⁻¹' Icc a b))
    (hp : 0 < volume.real (P 0 ⁻¹' Icc a b)) (hw : P 0 ⁻¹' Icc a b ⊆ W)
    (hK : Bornology.IsBounded K) (hD : ∀ᶠ h : ℝ in 𝓝[>] 0, P h ⁻¹' Icc a b ⊆ K)
    (offset : ℝ) (u : ℝ → Point (n+2)) {Y : ℝ → Spectrum} (hy : Readout P u a b Y) :
    Tendsto (fun h => (energyBand (P 0) (hf.continuous.comp
      (continuous_const.prodMk continuous_id)) hab hb hp offset).law
        (Y h) (h^(n+2))) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) :=
  (energy_poisson hf hne hs hab hb hp hw hK hD offset u).congr'
    ((spectrum_readout u (hD.mono (fun _ hx => hK.subset hx))).law_eq hy _)

end Moving

variable {n d : ℕ} {a b : ℝ} {H : Point d → ℝ} {W : Set (Point d)}

theorem AllOn.frames (hs : AllOn W H) (hf : ContDiff ℝ ∞ H) :
    Moving.OnFrames W (fun _ => H) :=
  fun m L F hL hr hd hw hp u => actions_rational F (Rat.cast_pos.mpr hL) hf hp
    (hs m L F hL hr hd hw) u

theorem quantum_poisson_on {H : Point (n+2) → ℝ} {W : Set (Point (n+2))}
    (hf : ContDiff ℝ ∞ H)
    (hne : ∀ᵐ x ∂volume.restrict W, partial₀ H x ≠ 0) (hs : AllOn W H)
    (hab : a ≤ b) (hb : IsCompact (H ⁻¹' Icc a b))
    (hp : 0 < volume.real (H ⁻¹' Icc a b)) (hw : H ⁻¹' Icc a b ⊆ W)
    (offset : ℝ) (u : ℝ → Point (n+2)) {Y : ℝ → Spectrum} (hy : QuantumReadout H u a b Y) :
    Tendsto (fun h => (energyBand H hf.continuous hab hb hp offset).law
      (Y h) (h^(n+2))) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) :=
  Moving.quantum_poisson (P := fun _ => H) (hf.comp contDiff_snd) hne (hs.frames hf)
    hab hb hp hw hb.isBounded (.of_forall fun _ => Subset.rfl) offset u hy

theorem energy_poisson_on {H : Point (n+2) → ℝ} {W : Set (Point (n+2))}
    (hf : ContDiff ℝ ∞ H)
    (hne : ∀ᵐ x ∂volume.restrict W, partial₀ H x ≠ 0) (hs : AllOn W H)
    (hab : a ≤ b) (hb : IsCompact (H ⁻¹' Icc a b))
    (hp : 0 < volume.real (H ⁻¹' Icc a b)) (hw : H ⁻¹' Icc a b ⊆ W)
    (offset : ℝ) (u : ℝ → Point (n+2)) :
    Tendsto (fun h => (energyBand H hf.continuous hab hb hp offset).law
      (region (H ⁻¹' Icc a b) H u h) (h^(n+2))) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) :=
  quantum_poisson_on hf hne hs hab hb hp hw offset u (region_readout u hb.isBounded)

end BerryTabor.Batch
