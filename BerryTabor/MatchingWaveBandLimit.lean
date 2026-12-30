module

public import BerryTabor.MatchingWaveBall

@[expose] public section


/-!
# Removing a spatial mask from the short angular operator
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Probe Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (Space coord lattice)
open Compactification

variable {d : ℕ} {a b M R : ℝ} {f : Point d → ℝ} {m : ℕ}
    (θ : Offset d) {X Y : ℝ → Spectrum} {B : Band}

theorem near_error {A C : ℝ → Operator d} (ha : Remainder 1 A) (hc : Remainder 1 C) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, (‖C h‖ + ‖A h‖)*‖A h‖^(d+1) < h^(d+1) := by
  obtain ⟨K,hK,hk⟩ := ha
  obtain ⟨L,hL,hl⟩ := hc
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun h : ℝ => ((L+K)*K^(d+1))*h) (𝓝[>] 0) (𝓝 0) :=
    by simpa using hh.const_mul ((L+K)*K^(d+1))
  filter_upwards [hk,hl,self_mem_nhdsWithin,he.eventually (gt_mem_nhds zero_lt_one)]
    with h ha' hc' (hp : 0 < h) hsmall
  rw [pow_one] at ha' hc'
  calc
    _ ≤ (L*h+K*h)*(K*h)^(d+1) := by gcongr
    _ = (((L+K)*K^(d+1))*h) * h^(d+1) := by rw [mul_pow]; ring
    _ < _ := mul_lt_of_lt_one_left (by positivity) hsmall

theorem sufficient_ball (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) (M : ℝ) :
    ∃ (R : ℝ) (m : ℕ), R + (d+1 : ℕ) ≤ (m : ℝ) ∧
      ∀ (θ : Offset d) (h : ℝ) (hh : h ≠ 0) (n : ℕ),
      ∀ i ∉ balls θ hh R (n+1), 2*M ≤ (f ∘ location θ h) i := by
  obtain ⟨R,hR⟩ := (hf (2*M)).exists_norm_le
  obtain ⟨m,hm⟩ := exists_nat_gt (R + (d+1 : ℕ))
  refine ⟨R,m,hm.le,?_⟩
  intro θ h hh n i hi
  by_contra ht
  have hb : ‖location θ h i‖ ≤ R := hR _ (le_of_not_ge ht)
  exact hi ((mem_balls θ hh _ _ _).mpr (hb.trans (le_add_of_nonneg_right (by positivity))))

namespace BoundedLower

variable (A : BoundedLower d)
    (hM : 1 ≤ M) (hab : ∀ x ∈ Icc a b, |x| ≤ M)
    (hm : R + (d+1 : ℕ) ≤ (m : ℝ))
    (hr : ∀ (h : ℝ) (hh : h ≠ 0) (n : ℕ),
      ∀ i ∉ balls θ hh R (n+1), 2*M ≤ (f ∘ location θ h) i)
    (hf : ∀ t, Bornology.IsBounded (f ⁻¹' Iic t))

include hM hab hm hr hf in
theorem short_compare (hd : 0 < d)
    (hX : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates ((A.cut m).shortFull f θ h) (Icc a b) (X h))
    (hY : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (A.shortFull f θ h) (Icc a b) (Y h))
    (hx : WeakPoisson B d X) : WeakPoisson B d Y := by
  have hw : Tendsto (fun h : ℝ => h^(d+1)/h^d) (𝓝[>] 0) (𝓝 0) := by
    apply (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
    rw [pow_succ',mul_div_cancel_right₀ _ (pow_pos hp d).ne']
  refine band_stable (S := (A.cut m).shortFull f θ) (T := A.shortFull f θ) hd hw hab ?_ hx
  have hc := (A.cut m).short_bound θ
  have hu := A.short_bound θ
  filter_upwards [hX,hY,near_error hc hu,near_error hu hc,self_mem_nhdsWithin]
    with h hX' hY' h1 h2 (hp : 0 < h)
  have hc' := (A.cut m).shortCoupling_sa θ h
  have hu' := A.shortCoupling_sa θ h
  obtain ⟨hs,_,⟨D⟩⟩ := elliptic_spectral θ hf hp.ne' hc'
  obtain ⟨ht,_,⟨E⟩⟩ := elliptic_spectral θ hf hp.ne' hu'
  have he (i) (hi : i ∈ balls θ hp.ne' R (d+1)) :=
    A.shortCoupling_agree θ (((mem_balls θ hp.ne' R _ i).mp hi).trans hm)
  refine ⟨hs,ht,pow_pos hp _,hX',hY',D,E,?_,?_⟩
  · exact near_of_decay _ D _ hc' hM (hr h hp.ne')
      (short_propagates θ (fun i => ((A.cut m).nice i).controlled) hp.ne' R)
      (d+1) (fun i hi => (he i hi).symm) h1
  exact near_of_decay _ E _ hu' hM (hr h hp.ne')
    (short_propagates θ A.controlled hp.ne' R) (d+1) he h2

end BoundedLower
end BerryTabor.Toroidal.RapidModes
