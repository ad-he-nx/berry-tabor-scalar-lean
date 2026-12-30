module

public import BerryTabor.MatchingUnitMotion
public import BerryTabor.ConcentrationDelete

@[expose] public section


/-!
# Uniform deterministic interpolation on the unit cube

The same estimates apply to every shift. A further exact retention with
vanishing mass loss can be made after rounding.
-/

noncomputable section

namespace BerryTabor

open MeasureTheory Set Topology Filter

theorem RoundsTo.of_eventually {d m : ℕ} {X Y Z : ℝ → Shift m → Spectrum}
    (hc : RoundsTo d X Y)
    (hp : ∀ η : ℝ, 0 < η → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u,
      Nonempty (Retention (Y h u) (Z h u)) ∧ h^d * ((Y h u).size - (Z h u).size) ≤ η) :
    RoundsTo d X Z := by
  obtain ⟨M,K,hM,he⟩ := hc
  refine ⟨M,K,hM,fun η hη => ?_⟩
  have ht := meshPoint_tendsto d
  filter_upwards [he _ (half_pos hη),ht.eventually (hp _ (half_pos hη)),
    ht.eventually self_mem_nhdsWithin] with h hh hret h₀
  intro u
  obtain ⟨c,hc,hd,hs⟩ := hh u
  obtain ⟨⟨e⟩,hl⟩ := hret (roundShift d (dyadicScale h) u)
  have hn := pow_nonneg (le_of_lt (show 0 < meshPoint d h from h₀)) d
  refine ⟨c.retain e,c.retain_close e hc,?_,
    (mul_le_mul_of_nonneg_left (c.retain_size e) hn).trans hs⟩
  apply (mul_le_mul_of_nonneg_left (c.retain_defect e) hn).trans
  rw [mul_add]
  exact (add_le_add hd hl).trans_eq (add_halves η)

namespace Rare.Box.UnitGrid

variable {d : ℕ} {h : ℝ}

def lossBound (d : ℕ) (h : ℝ) : ℝ :=
  (meshPoint d h / h)^d * (1+h)^d + (1+meshPoint d h)^d -
    2 * ((meshPoint d h / h)^d * (1-2*margin d h-h)^d)

theorem lossBound_tendsto (d : ℕ) : Tendsto (lossBound d) (𝓝[>] 0) (𝓝 0) := by
  have ht := (meshPoint_tendsto d).mono_right nhdsWithin_le_nhds
  have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hr := (mesh_ratio_limit d).pow d
  have hc : Continuous (fun h => (1-2*margin d h-h)^d) := by unfold margin; fun_prop
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have he := ((hr.mul ((hi.const_add 1).pow d)).add
    ((ht.const_add 1).pow d)).sub ((hr.mul hl).const_mul 2)
  unfold lossBound
  simpa [margin, Function.id_def, show (1:ℝ) + 1 - 2 = 0 by norm_num] using he

theorem loss_upper (H : Point d → ℝ) (hh : 0 < h) (hm : 0 < meshPoint d h)
    (hs : Stays d h) (hi : h ≤ 1 - 2*margin d h) (u : Shift d) :
    (meshPoint d h)^d * (pair H hh hm hs u).defect ≤ lossBound d h := by
  have hl : (1-2*margin d h-h)^d ≤ h^d * (pair H hh hm hs u).size := by
    change _ ≤ h^d * (Fintype.card ↥(middle (margin d h) h u) : ℝ)
    rw [Fintype.card_coe]
    exact (middle_patch hh (margin_nonneg d hh) u).card_lower hh hi
  have hscale : 0 ≤ (meshPoint d h / h)^d := by positivity
  have hA := mul_le_mul_of_nonneg_left (size_upper H hh u) hscale
  have hB := size_upper H hm (nextShift h u)
  have hC := mul_le_mul_of_nonneg_left hl hscale
  have he (y : ℝ) : (meshPoint d h / h)^d * (h^d * y) = (meshPoint d h)^d * y := by
    rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hh.ne')]
  rw [he] at hA hC
  rw [Coupling.defect, lossBound, mul_add, mul_sub, mul_sub]
  linarith only [hA,hB,hC]

theorem roundsTo {H : Point d → ℝ} (hf : ContDiff ℝ 1 H) :
    RoundsTo d (spectrum H) (spectrum H) := by
  obtain ⟨K,hK⟩ := pair_close hf
  refine ⟨2^d, K, by positivity, fun η hη => ?_⟩
  have ht := meshPoint_tendsto d
  filter_upwards [hK,self_mem_nhdsWithin,ht.eventually self_mem_nhdsWithin,
    ht.eventually (nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)),eventually_stays d,
    margin_small d,(lossBound_tendsto d).eventually (gt_mem_nhds hη)] with h hk hh hm ht hs hi hl
  change 0 < meshPoint d h at hm
  change meshPoint d h < 1 at ht
  intro u
  refine ⟨pair H hh hm hs u,hk hh hm hs u,(loss_upper H hh hm hs hi u).trans (le_of_lt hl),?_⟩
  exact ((mul_le_mul_of_nonneg_left (pair H hh hm hs u).size_le_right
    (pow_nonneg hm.le d)).trans (size_upper H hm (nextShift h u))).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) d)

theorem weyl (H : Point d → ℝ) (s : ℝ → Shift d) :
    Weyl d (fun h => spectrum H h (s h)) 1 := by
  have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun h => (1-h)^d) (𝓝[>] (0:ℝ)) (𝓝 1) by
      simpa using (hi.const_sub 1).pow d)
    (show Tendsto (fun h => (1+h)^d) (𝓝[>] (0:ℝ)) (𝓝 1) by
      simpa using (hi.const_add 1).pow d)
  · filter_upwards [self_mem_nhdsWithin,hi.eventually (gt_mem_nhds zero_lt_one)] with h hh h'
    exact size_lower H hh (le_of_lt h') (s h)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact size_upper H hh (s h)

end Rare.Box.UnitGrid
end BerryTabor
