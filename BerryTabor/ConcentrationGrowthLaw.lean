module

public import BerryTabor.ConcentrationGrowthMatrix
public import BerryTabor.MatchingWaveGrowingPhysical

@[expose] public section


/-!
# Scalar elliptic torus law for a smooth h-dependent angular prescription

An elliptic growth weight controls the real lower symbol and all its
mixed h and angular derivatives. Its action derivatives need only be
locally smooth. The lower symbol is fixed as a function of h, action,
the Hamiltonian jet and angle before making the transverse choice.

The intrinsic theorem uses only the Weyl matrix formula to identify
the operator on Haar L². The relative version also admits arbitrary
small errors measured relative to the principal symbol.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.SmoothLower

open Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point)
open RapidModes (GrowingLower GrowingPhysicalStatistics)

variable {n d k : ℕ}

namespace Weight

variable {H : Batch.FunctionSpace d} {U : Set (Point d)} (W : Weight H) (A : SmoothLower d k)

/-- All windows and h-dependent offsets with a common choice of H. -/
def Law (U : Set (Point d)) :=
  (∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t)) → ∀ a b (V : PhaseWindow volume H.val a b),
    H.val ⁻¹' Icc a b ⊆ U → ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset d,
      GrowingPhysicalStatistics V hν (W.physical A θ) ∧
      ∀ R : ℝ → Operator d,
        (∀ᶠ h : ℝ in 𝓝[>] 0,
          Balanced (basis Unit (lattice d)) (H.val ∘ location θ h) W.c (R h)) →
        Tendsto (fun h => ‖R h - W.coupling A θ h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) →
          GrowingPhysicalStatistics V hν (fun h => transport (torusUnitary d)
            (relativeSum (basis Unit (lattice d)) (H.val ∘ location θ h) W.c (R h)))

theorem transfer (hb : A.RelativeBounds W) (hg : RapidModes.GeneralLimit (W.growing A hb) U) :
    W.Law A U := by
  intro hf a b V hw
  obtain ⟨hν,hl⟩ := hg hf a b V hw
  refine ⟨hν,fun θ => ?_⟩
  have ht := W.negligible A hb θ
  constructor
  · have hs := (hl θ).2 (W.coupling A θ)
      (RapidModes.GrowingLower.small.mono fun h hh => W.balanced A hb θ h hh) ht
    exact hs.transport (fun _ => torusUnitary d)
  intro R hr hm
  have hn : Tendsto (fun h => ‖R h - (W.growing A hb).coupling θ h‖ / h^d)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hu := hm.add ht
    rw [zero_add] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact div_nonneg (norm_nonneg _) (by positivity)
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        (norm_sub_le_norm_sub_add_norm_sub _ (W.coupling A θ h) _) (by positivity)
  exact ((hl θ).2 R hr hn).transport (fun _ => torusUnitary d)

end Weight

theorem growing_prevalent {U : Set (Point (n+2))} (A : SmoothLower (n+2) k) (hU : IsOpen U) :
    Prevalent (Cube.shiftOn U) (fun H =>
      (∀ᵐ x ∂volume.restrict U, Jets.Regular H.val x) ∧
        ∀ W : Weight H, A.RelativeBounds W → W.Law A U) := by
  obtain ⟨D,hD,hp,hk⟩ := RapidModes.growing_prepared A.polynomial.recipe hU
  refine ⟨D,hD,fun H hH => ⟨(hp H hH).1,fun W hb => ?_⟩,hk⟩
  exact W.transfer A hb ((W.growing A hb).generalLimit (by omega)
    ((hp H hH).2 _ (W.follows A hb)))

/-- Intrinsic point-process limit on Haar L² of the flat torus. The matrix
condition `Realizes` uses the full h-dependent Weyl symbol without any
frequency truncation or expansion in h. The quantization is unique for
all sufficiently small h. -/
theorem elliptic_poisson {U : Set (Point (n+2))} (A : SmoothLower (n+2) k) (hU : IsOpen U) :
    Prevalent (Cube.shiftOn U) (fun H =>
      (∀ᵐ x ∂volume.restrict U, Jets.Regular H.val x) ∧
      ((∃ W : Weight H, A.RelativeBounds W) →
      (∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t)) → ∀ a b
        (V : PhaseWindow volume H.val a b), H.val ⁻¹' Icc a b ⊆ U →
        ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset (n+2),
          (∀ᶠ h : ℝ in 𝓝[>] 0, ∃! P : Wave (n+2), A.Realizes H θ h P) ∧
          ∀ P : ℝ → Wave (n+2), (∀ᶠ h : ℝ in 𝓝[>] 0, A.Realizes H θ h (P h)) →
            (∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (DiscreteBasis (P h))) ∧
            (∃ X : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (X h)) ∧
            ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (Y h)) →
              Tendsto (fun h => V.absoluteLaw hν (Y h) (h^(n+2)))
                (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.growing_prevalent hU
  refine ⟨D,hD,fun H hH => ⟨(hp H hH).1,?_⟩,hk⟩
  rintro ⟨W,hb⟩ hf a b V hw
  obtain ⟨hν,hl⟩ := (hp H hH).2 W hb hf a b V hw
  refine ⟨hν,fun θ => ?_⟩
  obtain ⟨hs,⟨X,hX⟩,hy⟩ := (hl θ).1
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, A.Realizes H θ h (W.physical A θ h) := by
    filter_upwards [hs,RapidModes.GrowingLower.small] with h ht hh
    exact W.realizes A hb hh ht.1
  refine ⟨he.mono fun h hh => ⟨_,hh,fun P hp => W.unique A hh hp⟩,fun P hP => ?_⟩
  have hu : ∀ᶠ h : ℝ in 𝓝[>] 0, P h = W.physical A θ h := by
    filter_upwards [he,hP] with h hh ht
    exact W.unique A hh ht
  refine ⟨?_,⟨X,?_⟩,fun Y hY => hy Y ?_⟩
  · filter_upwards [hs,hu] with h hh ht
    rw [ht]
    exact hh.2
  · filter_upwards [hX,hu] with h hh ht
    rwa [ht]
  filter_upwards [hY,hu] with h hh ht
  rwa [← ht]

end BerryTabor.Toroidal.Angular.SmoothLower
