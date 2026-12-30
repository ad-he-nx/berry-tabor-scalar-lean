module

public import BerryTabor.MatchingWaveBandLimit

@[expose] public section


/-!
# Elliptic limit for bounded lower symbols on the entire action space

For each observed band choose one integer mask far outside its low
sublevel set. Angular truncation and the final remainder are controlled
in operator norm. The intermediate comparison only uses the action
localization of low-energy states and their finite-window matching.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Probe Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (Space coord lattice)

variable {d : ℕ} {a b : ℝ} {f : Point d → ℝ} {W : Set (Point d)}
    (θ : Offset d) {X Y : ℝ → Spectrum} {B C : ℝ → Operator d}
    {V : PhaseWindow volume f a b} {hν : V.band.ν ≪ volume}

theorem statistics_of_elliptic (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))
    (hs : ∀ h, IsSelfAdjoint (B h))
    (h : ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates
      (perturbed (basis Unit (lattice d)) (f ∘ location θ h) (B h)) (Icc a b) (Y h)) →
      Tendsto (fun u => V.absoluteLaw hν (Y u) (u^d))
        (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) :
    Statistics V hν (fun h => perturbed (basis Unit (lattice d)) (f ∘ location θ h) (B h)) :=
  ⟨fun h => perturbed_selfAdjoint _ _ (hs h),fun h hh => (elliptic_spectral θ hf hh (hs h)).2.2,
    elliptic_readout θ hf hs a b,h⟩

theorem statistics_of_small (hd : 0 < d)
    (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))
    (hs : ∀ h, IsSelfAdjoint (B h)) (ht : ∀ h, IsSelfAdjoint (C h))
    (hn : Tendsto (fun h => ‖C h-B h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hx : Statistics V hν (fun h =>
      perturbed (basis Unit (lattice d)) (f ∘ location θ h) (B h))) :
    Statistics V hν (fun h => perturbed (basis Unit (lattice d)) (f ∘ location θ h) (C h)) := by
  obtain ⟨_,_,⟨X,hX⟩,hl⟩ := hx
  have hh := (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono
    (fun h hp => hX h hp.ne')
  exact statistics_of_elliptic θ hf ht fun _ hy => elliptic_stable θ V hν hd hf
    (.of_forall fun h => ⟨hs h,ht h⟩) hn hh hy (hl X hh)

namespace BoundedLower

variable (A : BoundedLower d) {m : ℕ} {M R : ℝ}

theorem short_statistics (hd : 0 < d)
    (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))
    (hM : 1 ≤ M) (hab : ∀ x ∈ Icc a b, |x| ≤ M)
    (hm : R + (d+1 : ℕ) ≤ (m : ℝ))
    (hr : ∀ (h : ℝ) (hh : h ≠ 0) (n : ℕ),
      ∀ i ∉ balls θ hh R (n+1), 2*M ≤ (f ∘ location θ h) i)
    (hc : Statistics V hν ((A.cut m).full f θ)) :
    Statistics V hν (A.shortFull f θ) := by
  have hs : Statistics V hν ((A.cut m).shortFull f θ) :=
    statistics_of_small θ hd hf ((A.cut m).coupling_sa θ) ((A.cut m).shortCoupling_sa θ)
      (by simpa only [Pi.sub_apply,norm_sub_rev] using
        small_tail ((A.cut m).coupling_error θ (d+1))) hc
  obtain ⟨_,_,⟨X,hX⟩,hl⟩ := hs
  have hh := (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono
    (fun h hp => hX h hp.ne')
  apply statistics_of_elliptic θ hf (A.shortCoupling_sa θ)
  intro Y hY
  have hw : WeakPoisson (V.band.cumulative hν).band d X :=
    (hl X hh).congr' (hh.mono fun _ he => absolute_unfolded V hν he.1 _)
  have hy := A.short_compare θ hM hab hm hr hf hd hh hY hw
  exact hy.congr' (hY.mono fun _ he => (absolute_unfolded V hν he.1 _).symm)

theorem limit (hd : 0 < d) (hc : ∀ m : ℕ, Limit (A.cut m) W f) :
    BoundedLimit A W f := by
  intro hf a b V hw
  let M := max 1 (max (-a) b)
  have hM : 1 ≤ M := le_max_left _ _
  have hab (x) (hx : x ∈ Icc a b) : |x| ≤ M := by
    have hu : max (-a) b ≤ M := le_max_right _ _
    exact abs_le.mpr ⟨by linarith [hx.1,le_max_left (-a) b],
      hx.2.trans ((le_max_right _ _).trans hu)⟩
  obtain ⟨R,m,hm,hr⟩ := sufficient_ball hf M
  obtain ⟨hν,hl⟩ := hc m hf a b V hw
  refine ⟨hν,fun θ => ?_⟩
  have hs := A.short_statistics θ hd hf hM hab hm (hr θ) (hl θ).1
  have ha : Statistics V hν (A.full f θ) :=
    statistics_of_small θ hd hf (A.shortCoupling_sa θ) (A.coupling_sa θ)
      (small_tail (A.coupling_error θ (d+1))) hs
  refine ⟨ha,fun T ht hn => ?_⟩
  have hu (h : ℝ) : IsSelfAdjoint (A.coupling θ h + T h) := by
    change star (_ + _) = _
    erw [star_add,(A.coupling_sa θ h).star_eq,(ht h).star_eq]
  exact statistics_of_small θ hd hf (A.coupling_sa θ) hu
    (by simpa only [add_sub_cancel_left] using hn) ha

end BoundedLower
end BerryTabor.Toroidal.RapidModes
