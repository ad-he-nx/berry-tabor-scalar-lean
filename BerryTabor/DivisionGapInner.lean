module

public import BerryTabor.DivisionGapObserveBounds

@[expose] public section


/-! # The Poisson lower bound on covered length -/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}

variable (hu : u < v)
    (hp : Tendsto (fun h => weylOrigin F hu (Z h) d h) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))

include hu hp in
theorem inner (ht : 0 < t) (ha : a < (v-u)*(1-Real.exp (-t))) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, a < length (values (Z h) F) (h^d*t) := by
  let f (z : ℝ) := (v-u) * (1 - Real.exp (-((t-z-z)*(1-z))))
  have hf : Continuous f := by unfold f; fun_prop
  have he : a < f 0 := by simpa [f] using ha
  have hs : ∀ᶠ z : ℝ in 𝓝[>] 0, a < f z ∧ z < 1 ∧ z < t/2 ∧ 0 < z := by
    filter_upwards [nhdsWithin_le_nhds (hf.continuousAt.eventually (lt_mem_nhds he)),
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
      nhdsWithin_le_nhds (gt_mem_nhds (half_pos ht)),self_mem_nhdsWithin]
      with z h₀ h₁ h₂ h₃ using ⟨h₀,h₁,h₂,h₃⟩
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := hs.exists
  obtain ⟨p,hp',ho⟩ := plateau h₃ (show t-z < t by linarith) h₃ h₁
  have hm := mass_lower (show z ≤ t-z by linarith) hp'
  have hl : a < (v-u)*(1-Real.exp (-p.mass)) := hz.trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr
      (neg_le_neg hm)) _) (sub_nonneg.mpr hu.le))

  filter_upwards [(observe_limit hu hp p).eventually (lt_mem_nhds hl),self_mem_nhdsWithin]
    with h hh (hh' : 0 < h)
  exact lt_of_lt_of_le hh ((clip_lower _ _ _ _ (pow_pos hh' d) ho).trans (clip_le _ _ _ _))

end BerryTabor.Gap
