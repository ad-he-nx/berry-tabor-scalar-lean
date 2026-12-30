module

public import BerryTabor.MatchingWaveMatrix
public import BerryTabor.RapidTheorem

@[expose] public section


/-!
# Consequences on any unitarily equivalent Hilbert space

The change of representation may depend arbitrarily on the parameter.
In particular one may use the ordinary Fourier transform on the torus.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Filter Topology
open Rare.Box (Point)
open Matching (TorusSpace)

variable {a b : ℝ} {d n : ℕ} {f : Point d → ℝ} {W : Set (Point d)}
    {A : Lower d} {V : PhaseWindow volume f a b} {hν : V.band.ν ≪ volume}
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def PhysicalStatistics (V : PhaseWindow volume f a b)
    (hν : V.band.ν ≪ volume) (P : ℝ → G →ₗ.[ℂ] G) : Prop :=
  (∀ h, IsSelfAdjoint (P h)) ∧
  (∀ h, h ≠ 0 → Nonempty (DiscreteBasis (P h))) ∧
  (∃ X : ℝ → Spectrum, ∀ h, h ≠ 0 → Enumerates (P h) (Icc a b) (X h)) ∧
  ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (Y h)) →
      Tendsto (fun h => V.absoluteLaw hν (Y h) (h^d))
        (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

theorem Statistics.transport {P : ℝ → State d →ₗ.[ℂ] State d} (hs : Statistics V hν P)
    (U : ℝ → G ≃ₗᵢ[ℂ] State d) :
    PhysicalStatistics V hν (fun h => Toroidal.transport (U h) (P h)) := by
  obtain ⟨hp,he,⟨X,hX⟩,hl⟩ := hs
  exact ⟨fun h => transport_sa _ (hp h),
    fun h hh => (he h hh).map (fun D => D.transport (U h)),
    ⟨X,fun h hh => (transport_enumerates _ _ _ _).mpr (hX h hh)⟩,
    fun Y hY => hl Y (hY.mono fun _ hy => (transport_enumerates _ _ _ _).mp hy)⟩

def PhysicalLimit (A : Lower d) (W : Set (Point d)) (f : Point d → ℝ) :=
  (∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) → ∀ a b (V : PhaseWindow volume f a b),
    f ⁻¹' Icc a b ⊆ W → ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset d,
      PhysicalStatistics V hν (A.physical f θ) ∧
      ∀ R : ℝ → Operator d, (∀ h, IsSelfAdjoint (R h)) →
        Tendsto (fun h => ‖R h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) →
          PhysicalStatistics V hν (fun h => transport (torusUnitary d) (A.withTail f θ R h))

theorem Limit.physical (hl : Limit A W f) : PhysicalLimit A W f := by
  intro hf a b V hw
  obtain ⟨hν,hs⟩ := hl hf a b V hw
  exact ⟨hν,fun θ => ⟨(hs θ).1.transport (fun _ => torusUnitary d),
    fun R hr hn => ((hs θ).2 R hr hn).transport (fun _ => torusUnitary d)⟩⟩

open Probe in
theorem physical_prevalent {W : Set (Point (n+2))} (A : Lower (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧ PhysicalLimit A W H.val) := by
  obtain ⟨D,hD,hp,hk⟩ := prevalent A hW
  exact ⟨D,hD,fun H hu => ⟨(hp H hu).1,(hp H hu).2.physical⟩,hk⟩

end BerryTabor.Toroidal.RapidModes
