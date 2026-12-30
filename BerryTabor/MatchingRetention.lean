module

public import BerryTabor.MatchingUnitPhase

@[expose] public section


/-!
# Transfer from expanding retained spectra

A family of exact inclusions and Weyl counts suffices in place of
quasimodes. Neither the density nor the inclusions on the retained sets
must be uniform in the chosen exhaustion.
-/

noncomputable section

namespace BerryTabor

open MeasureTheory Set Topology Filter

variable {X Y : ℝ → Spectrum} {d : ℕ} {a b δ : ℝ}

theorem Retention.couplings (hret : ∀ᶠ h in 𝓝[>] (0:ℝ), Nonempty (Retention (Y h) (X h)))
    (hX : Weyl d X a) (hY : Weyl d Y b) (hδ : b-a < δ) :
    ∃ m : ∀ h, Coupling (X h) (Y h),
      ∀ᶠ h in 𝓝[>] (0:ℝ), (m h).Close (h^(d+1)) ∧ h^d * (m h).defect ≤ δ := by
  classical
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ c : Coupling (X h) (Y h),
      c.Close (h^(d+1)) ∧ h^d * c.defect ≤ δ := by
    filter_upwards [hret,(hY.sub hX).eventually (gt_mem_nhds hδ),self_mem_nhdsWithin]
      with h hh hmass h₀
    obtain ⟨e⟩ := hh
    let c : Coupling (X h) (Y h) :=
      ⟨(X h).Label,inferInstance,Function.Embedding.refl _,e.embed⟩
    refine ⟨c,fun i => ?_,?_⟩
    · change |(X h).level i - (Y h).level (e.embed i)| ≤ _
      rw [e.level,sub_self,abs_zero]
      exact pow_nonneg (le_of_lt h₀) _
    · have hsize : c.size = (X h).size := rfl
      rw [Coupling.defect,hsize,sub_self,zero_add,mul_sub]
      exact le_of_lt hmass
  let Good (h : ℝ) (c : Coupling (X h) (Y h)) :=
    c.Close (h^(d+1)) ∧ h^d*c.defect ≤ δ
  refine ⟨fun h => if ex : ∃ c, Good h c then ex.choose else .empty _ _,?_⟩
  filter_upwards [he] with h hh
  change ∃ c, Good h c at hh
  simp only [dite_eq_left hh]
  exact hh.choose_spec

theorem PhaseBand.law_of_retention (V : PhaseBand) (hd : 0 < d)
    (hW : Weyl d Y V.mass)
    (h : ∀ t : ℝ, 0 < t → ∃ X r, RationalLaw d X r ∧ V.Subvolume r ∧
      V.mass - r.volumeOn V.a V.b < t ∧ Weyl d X (r.volumeOn V.a V.b) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), Nonempty (Retention (Y h) (X h))) :
    Tendsto (fun h => V.law (Y h) (h^d)) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  have ha : V.ν ≪ volume := by
    apply V.ac
    intro t ht
    obtain ⟨_,r,_,hs,hm,_⟩ := h t ht
    exact ⟨r,hs,hm.le⟩
  let B := (V.cumulative ha).band
  have hB : B.mass = V.mass := by
    change V.F V.b - V.F V.a = _
    rw [V.bottom ha,V.top,add_sub_cancel_left]
  have hP : Physical B V.a V.b := (V.cumulative ha).physical
  have hlim : PoissonLimit B d Y := by
    refine poissonLimit_of_approximations B hd hW.bounded fun p t ht => ?_
    have hK := mul_nonneg (inv_nonneg.mpr B.mass_pos.le) p.mass_nonneg
    let δ := t / (1 + B.mass⁻¹ * p.mass)
    have hδ : 0 < δ := by unfold δ; positivity
    have he : δ * (1 + B.mass⁻¹ * p.mass) = t := div_mul_cancel₀ _ (by positivity)
    obtain ⟨X,r,hL,hs,hm,hX,hret⟩ := h δ hδ
    obtain ⟨c,hc⟩ := Retention.couplings hret hX hW hm
    refine ⟨X,c,mixture B V.a V.b p r,?_,hP.model hL hX.bounded p,?_⟩
    · filter_upwards [hc] with h hh
      exact ⟨hh.1,hh.2.trans (by nlinarith)⟩
    · apply (hP.mixture_error p (V.dominates ha hs)).trans
      rw [← hB] at hm
      exact (mul_le_mul_of_nonneg_left hm.le hK).trans (by linarith)
  have hor : V.origins = B.origins := by
    apply Subtype.ext
    change uniformBand V.offset (V.offset + V.mass) = uniformBand (V.F V.a) (V.F V.b)
    rw [V.bottom ha,V.top]
  unfold PhaseBand.law
  rw [hor]
  exact hlim.weak

end BerryTabor
