module

public import BerryTabor.DivisionGapInner

@[expose] public section


/-! # Convergence of the total covered length, including the endpoint error -/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}

variable (hu : u < v)
    (hw : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, F ((Z h).level i) ∈ Icc u v)
    (hp : Tendsto (fun h => weylOrigin F hu (Z h) d h) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))

variable [NeZero d]

theorem power_limit (d : ℕ) [NeZero d] :
    Tendsto (fun h : ℝ => h^d) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_pow (NeZero.ne d)] using hh.pow d

include hu hw hp in
theorem outer (ht : 0 ≤ t) (hb : (v-u)*(1-Real.exp (-t)) < b) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, length (values (Z h) F) (h^d*t) < b := by
  let f (z : ℝ) := ((v-u) * (1 - Real.exp (-(t+z-(-z)))))/(1-z)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have he : f 0 < b := by simpa [f] using hb
  have hs : ∀ᶠ z : ℝ in 𝓝[>] 0, f z < b ∧ z < 1 ∧ 0 < z := by
    filter_upwards [nhdsWithin_le_nhds (hf.eventually (gt_mem_nhds he)),
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin]
      with z h₀ h₁ h₂ using ⟨h₀,h₁,h₂⟩
  obtain ⟨z,hz,h₁,h₂⟩ := hs.exists
  obtain ⟨p,hp',ho⟩ := plateau (neg_lt_zero.mpr h₂) (show t < t+z by linarith) h₂ h₁
  have hm := mass_upper (show -z ≤ t+z by linarith) ho
  have hl : (v-u)*(1-Real.exp (-p.mass))/(1-z) < b := lt_of_le_of_lt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (Real.exp_le_exp.mpr (neg_le_neg hm)) _) (sub_nonneg.mpr hu.le)) (sub_nonneg.mpr h₁.le)) hz
  have hq := ((observe_limit hu hp p).div_const (1-z)).add ((power_limit d).mul_const t)
  rw [zero_mul,add_zero] at hq
  filter_upwards [hq.eventually (gt_mem_nhds hl),hw,self_mem_nhdsWithin]
    with h hh hW (h₀ : 0 < h)
  have he := clip_upper u v (Z h) F (pow_pos h₀ d) hp'
  rw [mul_comm (1-z),← le_div_iff₀ (sub_pos.mpr h₁)] at he
  exact lt_of_le_of_lt ((length_le hW (mul_nonneg (pow_pos h₀ d).le ht)).trans
    (add_le_add he le_rfl)) hh

include hu hw hp in
theorem length_limit (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun h : ℝ => length (values (Z h) F) (h^d*t))
      (𝓝[>] (0:ℝ)) (𝓝 ((v-u)*(1-Real.exp (-t)))) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => outer hu hw hp ht hb⟩

  rcases ht.eq_or_lt with h|h
  · subst t
    simp only [neg_zero,Real.exp_zero,sub_self,mul_zero] at ha
    exact .of_forall fun _ => lt_of_lt_of_le ha measureReal_nonneg
  exact inner hu hp h ha

end BerryTabor.Gap
