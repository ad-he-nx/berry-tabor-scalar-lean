module

public import BerryTabor.ConcentrationClassicalMatrix

@[expose] public section


/-!
# Scalar flat-torus theorem for classical symbols

The quantization rule is fixed before the transverse choice of H.
The asymptotic remainder may depend on H and need not be differentiable
or continuous in h. Every admissible remainder and every h-dependent
shift are allowed simultaneously.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.Prescription

open Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point)
open RapidModes (GrowingLower GrowingPhysicalStatistics)
open SmoothLower (Weight Wave)

variable {n d k : ℕ} {H : Batch.FunctionSpace d}

/-- A bandwise statement simultaneously covering all windows, symbols
with the given asymptotic coefficients, and offsets. -/
def Conclusion (A : Prescription d k) (U : Set (Point d)) (H : Batch.FunctionSpace d) :=
  ∀ W : Weight H, A.Growth W → (∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t)) → ∀ a b
    (V : PhaseWindow volume H.val a b), H.val ⁻¹' Icc a b ⊆ U →
    ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset d,
      ∀ p : AngularFamily d, A.ClassicalSymbol W p →
        (∀ᶠ h : ℝ in 𝓝[>] 0, ∃! P : Wave d, Weyl H p θ h P) ∧
        ∀ P : ℝ → Wave d, (∀ᶠ h : ℝ in 𝓝[>] 0, Weyl H p θ h (P h)) →
          GrowingPhysicalStatistics V hν P

theorem classical_prevalent {U : Set (Point (n+2))} (A : Prescription (n+2) k) (hU : IsOpen U) :
    Prevalent (Cube.shiftOn U) (fun H =>
      (∀ᵐ x ∂volume.restrict U, Jets.Regular H.val x) ∧ A.Conclusion U H) := by
  obtain ⟨D,hD,hp,hk⟩ := RapidModes.growing_prevalent A.recipe hU
  refine ⟨D,hD,fun H hH => ⟨(hp H hH).1,?_⟩,hk⟩
  intro W hg hf a b V hw
  obtain ⟨hν,hl⟩ := ((hp H hH).2 _ (A.elliptic_follows W hg)).1 hf a b V hw
  refine ⟨hν,?_⟩
  rintro θ p ⟨r,hr,hp⟩
  have ht : GrowingPhysicalStatistics V hν (A.physical W hg r θ) :=
    ((hl θ).2 (A.expansion W hg r θ) (A.balanced hg hr θ)
      (A.negligible hg hr θ)).transport (fun _ => torusUnitary _)
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, Weyl H p θ h (A.physical W hg r θ h) := by
    filter_upwards [ht.1,A.classical_entry W hg r θ hr,hp] with h hh hu hq
    refine ⟨hh.1,fun z => ⟨A.physical_dom W hg r θ h z,fun w => ?_⟩⟩
    rw [hq]
    exact hu z w
  refine ⟨he.mono fun h hh => ⟨_,hh,fun P hp => A.unique W hg r hh hp⟩,fun P hP => ?_⟩
  have hu : ∀ᶠ h : ℝ in 𝓝[>] 0, P h = A.physical W hg r θ h := by
    filter_upwards [he,hP] with h hh ha
    exact A.unique W hg r hh ha
  obtain ⟨hs,⟨X,hX⟩,hy⟩ := ht
  refine ⟨?_,⟨X,?_⟩,fun Y hY => hy Y ?_⟩
  · filter_upwards [hs,hu] with h hh ht
    rwa [ht]
  · filter_upwards [hX,hu] with h hh ht
    rwa [ht]
  filter_upwards [hY,hu] with h hh ht
  rwa [← ht]

theorem Conclusion.origins {U : Set (Point d)} {A : Prescription d k}
    (hc : A.Conclusion U H) (hd : 0 < d) {W : Weight H} (hg : A.Growth W)
    (hf : ∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t)) (θ : Offset d)
    {p : AngularFamily d} (hp : A.ClassicalSymbol W p)
    {P : ℝ → Wave d} (hP : ∀ᶠ h : ℝ in 𝓝[>] 0, Weyl H p θ h (P h)) :
    AllOrigins volume H.val U P d := by
  apply all_origins hd
  intro a b V hw
  obtain ⟨hν,hl⟩ := hc W hg hf a b V hw
  exact ⟨hν,((hl θ p hp).2 P hP).2.2⟩

/-- Intrinsic Haar L² theorem. The symbol hypothesis is an ordinary
finite asymptotic expansion. `Weyl` is the exact Fourier midpoint
formula, with self-adjointness and the Fourier characters in the domain.
`AllOrigins` permits every fixed unfolded subinterval of positive length. -/
theorem classical_poisson {U : Set (Point (n+2))} (A : Prescription (n+2) k) (hU : IsOpen U) :
    Prevalent (Cube.shiftOn U) (fun H =>
      (∀ᵐ x ∂volume.restrict U, Jets.Regular H.val x) ∧
      (∀ W : Weight H, A.Growth W → (∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t)) → ∀ a b
        (V : PhaseWindow volume H.val a b), H.val ⁻¹' Icc a b ⊆ U →
        ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset (n+2),
          ∀ p : AngularFamily (n+2), A.ClassicalSymbol W p →
            (∀ᶠ h : ℝ in 𝓝[>] 0, ∃! P : Wave (n+2), Weyl H p θ h P) ∧
            ∀ P : ℝ → Wave (n+2), (∀ᶠ h : ℝ in 𝓝[>] 0, Weyl H p θ h (P h)) →
              (∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty (DiscreteBasis (P h))) ∧
              (∃ X : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (X h)) ∧
              AllOrigins volume H.val U P (n+2) ∧
              ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (Y h)) →
                Tendsto (fun h => V.absoluteLaw hν (Y h) (h^(n+2)))
                  (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.classical_prevalent hU
  refine ⟨D,hD,fun H hH => ⟨(hp H hH).1,?_⟩,hk⟩
  intro W hg hf a b V hw
  obtain ⟨hν,hl⟩ := (hp H hH).2 W hg hf a b V hw
  refine ⟨hν,fun θ p hq => ⟨(hl θ p hq).1,fun P hP => ?_⟩⟩
  obtain ⟨hs,hx,hy⟩ := (hl θ p hq).2 P hP
  exact ⟨hs.mono fun _ h => h.2,hx,(hp H hH).2.origins (by omega) hg hf θ hq hP,hy⟩

end BerryTabor.Toroidal.Angular.Prescription
