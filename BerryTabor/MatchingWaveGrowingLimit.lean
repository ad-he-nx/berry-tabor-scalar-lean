module

public import BerryTabor.MatchingWaveGrowingBand

@[expose] public section


/-!
# Elliptic limit with unbounded lower-order coefficients

The noncompact symbol is determined only by relative estimates in action.
For each fixed energy window we invoke one compact problem outside a
sufficiently large sublevel set and compare both spectral subspaces.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Probe Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (Space coord lattice)

variable {d : ℕ} {a b : ℝ} {f : Point d → ℝ} {W : Set (Point d)}
    {A : GrowingLower f} {V : PhaseWindow volume f a b} {hν : V.band.ν ≪ volume}

theorem GrowingStatistics.congr {P Q : ℝ → State d →ₗ.[ℂ] State d}
    (hs : GrowingStatistics V hν P) (he : ∀ᶠ h : ℝ in 𝓝[>] 0, P h = Q h) :
    GrowingStatistics V hν Q := by
  obtain ⟨hp,⟨X,hX⟩,hl⟩ := hs
  refine ⟨?_,⟨X,?_⟩,fun Y hY => hl Y ?_⟩
  · filter_upwards [hp,he] with h hh hu
    rwa [← hu]
  · filter_upwards [hX,he] with h hh hu
    rwa [← hu]
  filter_upwards [hY,he] with h hh hu
  rwa [hu]

theorem GeneralLimit.growing (hg : GeneralLimit A W) : GrowingLimit A W := by
  intro hf a b V hw
  obtain ⟨hν,hl⟩ := hg hf a b V hw
  refine ⟨hν,fun θ => ⟨(hl θ).1,fun R hs hn => ?_⟩⟩
  have he (h : ℝ) : ∃ L, h ≠ 0 →
      WeightInverse (basis Unit (lattice d)) (f ∘ location θ h) A.c L := by
    by_cases hh : h ≠ 0
    · obtain ⟨L,hL⟩ := weightInverse (basis Unit (lattice d))
        (finite_location θ hf hh) (fun _ => A.pos _)
      exact ⟨L,fun _ => hL⟩
    exact ⟨0,fun h => (hh h).elim⟩
  choose L hL using he
  let T (h : ℝ) := A.coupling θ h + R h*L h
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Balanced (basis Unit (lattice d)) (f ∘ location θ h) A.c (T h) := by
    filter_upwards [GrowingLower.small,self_mem_nhdsWithin] with h hu (hp : 0 < h)
    exact (A.balanced θ hu).vadd (hL h hp.ne') (hs h)
  have ht : Tendsto (fun h => ‖T h - A.coupling θ h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
      exact div_nonneg (norm_nonneg _) (pow_nonneg hp.le _)
    filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
    rw [show T h = A.coupling θ h + R h*L h from rfl,add_sub_cancel_left]
    exact div_le_div_of_nonneg_right ((hL h hp.ne').norm (R h)) (pow_nonneg hp.le _)
  apply ((hl θ).2 T hb ht).congr
  filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
  exact (hL h hp.ne').vadd (A.coupling θ h) (R h)

namespace GrowingLower

variable (A : GrowingLower f)

theorem generalLimit (hd : 0 < d) (hc : ∀ m : ℕ, Limit (A.cut m) W f) :
    GeneralLimit A W := by
  intro hf a b V hw
  let M := max 1 (max |A.c| (max (-a) b))
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : |A.c| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hab (x) (hx : x ∈ Icc a b) : |x| ≤ M := by
    have hu : max (-a) b ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    exact abs_le.mpr ⟨by linarith [hx.1,le_max_left (-a) b],
      hx.2.trans ((le_max_right _ _).trans hu)⟩
  obtain ⟨r,m,hm,hr⟩ := sufficient_ball hf ((4*M-A.c)/2)
  obtain ⟨hν,hl⟩ := hc m hf a b V hw
  refine ⟨hν,fun θ => ?_⟩
  have ht : Statistics V hν ((A.cut m).shortFull f θ) :=
    statistics_of_small θ hd hf ((A.cut m).coupling_sa θ) ((A.cut m).shortCoupling_sa θ)
      (by simpa only [Pi.sub_apply,norm_sub_rev] using
        small_tail ((A.cut m).coupling_error θ (d+1))) (hl θ).1
  obtain ⟨_,_,⟨X,hX⟩,hx⟩ := ht
  have hh := (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono
    (fun h hp => hX h hp.ne')
  have hp : WeakPoisson (V.band.cumulative hν).band d X :=
    (hx X hh).congr' (hh.mono fun _ he => absolute_unfolded V hν he.1 _)
  have hR (h : ℝ) (hh : h ≠ 0) (n : ℕ) (i) (hi : i ∉ balls θ hh r (n+1)) :
      4*M ≤ (f ∘ location θ h) i + A.c := by
    linarith [hr θ h hh n i hi]
  have hu (R : ℝ → Operator d)
      (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, Balanced (basis Unit (lattice d)) (f ∘ location θ h) A.c (R h))
      (hn : Tendsto (fun h => ‖R h - A.coupling θ h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0)) :
      GrowingStatistics V hν (A.general θ R) := by
    have he := A.spectral θ hf hs hn
    refine ⟨he,eventual_readout he a b,fun Y hY => ?_⟩
    have hy := A.compare θ hd hf hM hM' hab hm hR hs hn hh hY hp
    exact hy.congr' (hY.mono fun _ h => (absolute_unfolded V hν h.1 _).symm)
  refine ⟨hu (A.coupling θ) (small.mono fun _ h => A.balanced θ h) ?_,hu⟩
  simp only [sub_self,norm_zero,zero_div]
  exact tendsto_const_nhds

theorem limit (hd : 0 < d) (hc : ∀ m : ℕ, Limit (A.cut m) W f) : GrowingLimit A W :=
  (A.generalLimit hd hc).growing

end GrowingLower
end BerryTabor.Toroidal.RapidModes
