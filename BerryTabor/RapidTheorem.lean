module

public import BerryTabor.RapidShort
public import BerryTabor.MatchingWaveRapid

@[expose] public section


/-! # Poisson statistics of elliptic torus operators with smooth angular modes

The full operator acts on the maximal domain of the principal Fourier
multiplier. A fixed sequence of Hermitian angular symbols is quantified
before the prevalent set. The remainder and the shift can be chosen
afterwards. Every eigenvalue of the actual operator in the closed
energy band is counted with its Hilbert-space multiplicity.
-/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand}


def Statistics {f : Point d → ℝ} (V : PhaseWindow volume f a b)
    (hν : V.band.ν ≪ volume) (P : ℝ → State d →ₗ.[ℂ] State d) : Prop :=
  (∀ h, IsSelfAdjoint (P h)) ∧
  (∀ h, h ≠ 0 → Nonempty (DiscreteBasis (P h))) ∧
  (∃ X : ℝ → Spectrum, ∀ h, h ≠ 0 → Enumerates (P h) (Icc a b) (X h)) ∧
  ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (Y h)) →
      Tendsto (fun h => V.absoluteLaw hν (Y h) (h^d))
        (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

def Limit (A : Lower d) (W : Set (Point d)) (f : Point d → ℝ) :=
  (∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) → ∀ a b (V : PhaseWindow volume f a b),
    f ⁻¹' Icc a b ⊆ W → ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset d,
      Statistics V hν (A.full f θ) ∧

      ∀ R : ℝ → Operator d, (∀ h, IsSelfAdjoint (R h)) →
        Tendsto (fun h => ‖R h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) →
          Statistics V hν (A.withTail f θ R)

theorem ShortLimit.limit {A : Lower d} {W : Set (Point d)} {f : Point d → ℝ}
    (hs : ShortLimit A W f) (hd : 0 < d) : Limit A W f := by
  intro hf a b V hw
  obtain ⟨hν,hl⟩ := hs hf a b V hw
  refine ⟨hν,fun θ => ?_⟩
  obtain ⟨_,⟨Y,hY⟩,hp⟩ := hl θ
  have hh : ∀ X : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0,
      Enumerates (A.full f θ h) (Icc a b) (X h)) →
      Tendsto (fun h => V.absoluteLaw hν (X h) (h^d))
        (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) :=
    fun X hX => A.short_stable θ V hν hd hf hY hX (hp Y hY)
  refine ⟨⟨A.selfAdjoint θ f,fun _ hn => (A.spectral θ hf hn).2.2,
    A.readout θ hf a b,hh⟩,fun R hr he => ?_⟩
  have hu (h : ℝ) : IsSelfAdjoint (A.coupling θ h + R h) := by
    change star (_ + _) = _
    erw [star_add,(A.coupling_sa θ h).star_eq,(hr h).star_eq]
  refine ⟨fun h => perturbed_selfAdjoint _ _ (hu h),
    fun h hn => (elliptic_spectral θ hf hn (hu h)).2.2,elliptic_readout θ hf hu a b,
    fun Z hZ => ?_⟩

  obtain ⟨X,hX⟩ := A.readout θ hf a b
  have hx : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (A.full f θ h) (Icc a b) (X h) :=
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono fun h h' => hX h h'.ne'
  exact A.withTail_stable θ V hν hd hf hr he hx hZ (hh X hx)

theorem prevalent {W : Set (Point (n+2))} (A : Lower (n+2)) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧ Limit A W H.val) := by
  obtain ⟨D,hD,hp,hk⟩ := short_prevalent A hW
  exact ⟨D,hD,fun H hu => ⟨(hp H hu).1,(hp H hu).2.limit (by omega)⟩,hk⟩

end BerryTabor.Toroidal.RapidModes
