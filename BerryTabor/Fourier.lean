module

public import BerryTabor.MovingSupported
public import BerryTabor.MatchingMovingVolume
public import BerryTabor.RareStability

@[expose] public section


/-! # The scalar limit for semiclassical Fourier multipliers

Fix an open action region W. Choose the smooth lower-order terms before
sampling. All variations vanish outside W. The principal symbol determines
the global unfolding, while the actual quantum spectrum is evaluated at
positive h and can have any smooth remainder smaller than h^d on compacta.
-/
noncomputable section
namespace BerryTabor
open Probe Filter MeasureTheory Set Topology Batch Batch.Moving
open scoped ENNReal ContDiff
open Rare.Box (Point partial₀)

def FourierLimit {d : ℕ} (W : Set (Point d)) (P : ℝ → Point d → ℝ) :=
  ∀ a b : ℝ, a ≤ b → IsCompact (P 0 ⁻¹' Icc a b) → 0 < volume.real (P 0 ⁻¹' Icc a b) →
    P 0 ⁻¹' Icc a b ⊆ W → volume (P 0 ⁻¹' Iio a) ≠ ⊤ →
    ∀ K : Set (Point d), Bornology.IsBounded K →
    (∀ᶠ h : ℝ in 𝓝[>] 0, P h ⁻¹' Icc a b ⊆ K) →
    ∃ hv : sublevel (P 0) a < sublevel (P 0) b,
      ∀ u : ℝ → Point d,
        (∀ h, IsSelfAdjoint (quantum (P h) (u h) h)) ∧
        (∃ Y, Moving.Readout P u a b Y) ∧
        ∀ Y, Moving.Readout P u a b Y →
          Tendsto (fun h => absoluteLaw (P 0) hv (Y h) (h^d))
            (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

def FourierExpansion {d : ℕ} (W : Set (Point d)) (P : ℝ → Point d → ℝ) :=
  ∀ Q : ℝ → Point d → ℝ, ContDiff ℝ ∞ (Function.uncurry Q) →
    SameExpansion W P Q → FourierLimit W Q


variable {n : ℕ} {W : Set (Point (n+2))}

theorem fourier_of_frames {P : ℝ → Point (n+2) → ℝ}
    (hne : ∀ᵐ x ∂volume.restrict W, partial₀ (P 0) x ≠ 0) (hs : OnFrames W P) :
    FourierExpansion W P := by
  intro Q hf he a b hab hb hp hw hfin K hK hD
  have hn : ∀ᵐ x ∂volume.restrict W, partial₀ (Q 0) x ≠ 0 := by rw [← he.1]; exact hne
  have hf₀ : ContDiff ℝ ∞ (Q 0) := hf.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨sublevel_lt_on hf₀ hn hab hb hp hw hfin,fun u =>
    ⟨fun _ => quantum_selfAdjoint _ _ _,
      ⟨_,spectrum_readout u (hD.mono (fun _ hx => hK.subset hx))⟩,?_⟩⟩
  exact fun _ hy => Moving.absolute_poisson hf hn (hs.stable he)
    hab hb hp hw hfin hK hD u hy

theorem FourierExpansion.exact {P : ℝ → Point (n+2) → ℝ}
    (h : FourierExpansion W P) (hs : ContDiff ℝ ∞ (Function.uncurry P)) :
    FourierLimit W P := by
  refine h P hs ⟨rfl,?_⟩
  intro _ _ _ δ hδ
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  intro x _
  rw [sub_self,abs_zero]
  positivity

theorem fourier_prevalent (hW : IsOpen W) (C : Correction (n+2)) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧ FourierExpansion W (C.symbol H)) := by
  obtain ⟨A,hA,hp,hk⟩ := Moving.supported_prevalent C hW
  refine ⟨A,hA,fun H hH => ⟨(hp H hH).1,?_⟩,hk⟩
  apply fourier_of_frames _ ((hp H hH).2.frames (by rw [C.zero]; exact H.smooth))
  rw [C.zero]
  exact partial_nonzero (hp H hH).1

end BerryTabor

