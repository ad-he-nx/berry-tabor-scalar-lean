module

public import BerryTabor.MatchingWavePhysical
public import BerryTabor.ConcentrationRapidLower

@[expose] public section


/-!
# The angular tail does not affect the elliptic Poisson limit

An arbitrary extra bounded self-adjoint term that is small on the
mean-spacing scale is allowed in the last theorem as well.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes.Lower

open MeasureTheory Set Filter Topology
open IntegralActions (lattice)
open Rare.Box (Point)

variable {a b h : ℝ} {d : ℕ} {f : Point d → ℝ}
    (A : Lower d) (θ : Offset d)
    (V : PhaseWindow volume f a b) (hν : V.band.ν ≪ volume)
    {X Y : ℝ → Spectrum}

theorem spectral (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) (hh : h ≠ 0) :
    IsSelfAdjoint (A.full f θ h) ∧ (∃ (c : ℝ) (K : Operator d), Inverts (A.full f θ h) c K) ∧
      Nonempty (DiscreteBasis (A.full f θ h)) :=
  elliptic_spectral θ hf hh (A.coupling_sa θ h)

theorem readout (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) (a b : ℝ) :
    ∃ X : ℝ → Spectrum, ∀ h : ℝ, h ≠ 0 → Enumerates (A.full f θ h) (Icc a b) (X h) :=
  elliptic_readout θ hf (A.coupling_sa θ) a b

theorem short_stable (hd : 0 < d) (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))
    (hX : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (A.shortFull f θ h) (Icc a b) (X h))
    (hY : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (A.full f θ h) (Icc a b) (Y h))
    (hx : Tendsto (fun h => V.absoluteLaw hν (X h) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) :
    Tendsto (fun h => V.absoluteLaw hν (Y h) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) :=
  elliptic_stable θ V hν hd hf
    (.of_forall fun h => ⟨A.shortCoupling_sa θ h,A.coupling_sa θ h⟩)
    (small_tail (A.coupling_error θ (d+1))) hX hY hx

def withTail (f : Point d → ℝ) (θ : Offset d) (R : ℝ → Operator d) (h : ℝ) :
    State d →ₗ.[ℂ] State d :=
  perturbed (basis Unit (lattice d)) (f ∘ location θ h) (A.coupling θ h + R h)

theorem withTail_stable (hd : 0 < d) (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))
    {R : ℝ → Operator d} (hs : ∀ h, IsSelfAdjoint (R h))
    (hr : Tendsto (fun h => ‖R h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hX : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (A.full f θ h) (Icc a b) (X h))
    (hY : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (A.withTail f θ R h) (Icc a b) (Y h))
    (hx : Tendsto (fun h => V.absoluteLaw hν (X h) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) :
    Tendsto (fun h => V.absoluteLaw hν (Y h) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  have hsa (h) : IsSelfAdjoint (A.coupling θ h + R h) := by
    change star (_ + _) = _
    erw [star_add,(A.coupling_sa θ h).star_eq,(hs h).star_eq]
  apply elliptic_stable θ V hν hd hf (A := A.coupling θ) (C := fun h => A.coupling θ h + R h)
    (.of_forall fun h => ⟨A.coupling_sa θ h,hsa h⟩) _ hX hY hx
  simpa only [add_sub_cancel_left] using hr

end BerryTabor.Toroidal.RapidModes.Lower
