module

public import BerryTabor.MatchingWaveTests

@[expose] public section


/-!
# Local unfolding for displacements small compared with the mean spacing

At almost every physical origin all nearby energies have the same
linear approximation and lie on the same side of each band endpoint.
-/

noncomputable section

namespace BerryTabor.Toroidal

open MeasureTheory Set Filter Topology

theorem origin_ne (B : Band) (a : ℝ) : ∀ᵐ e ∂B.μ, e ≠ a := by
  have hn : ∀ᵐ e ∂B.μ, B.F e ≠ B.F a := by
    apply ae_iff.mpr
    simp only [ne_eq,not_not]
    change B.μ (B.F ⁻¹' {B.F a}) = 0
    rw [← Measure.map_apply B.mono.measurable (measurableSet_singleton _),B.uniform,
      uniformBand,Measure.smul_apply]
    simp
  exact hn.mono fun _ h e => h (congrArg _ e)

theorem endpoints {a b e x y r : ℝ} (ha : r < |e-a|) (hb : r < |e-b|)
    (hx : |x-e| ≤ r) (hy : |y-e| ≤ r) :
    x ∈ Icc a b ↔ y ∈ Icc a b := by
  rw [mem_Icc,mem_Icc]
  rw [abs_le] at hx hy
  rw [lt_abs] at ha hb
  grind

theorem local_displacements (B : Band) {d : ℕ} (hd : 0 < d)
    {w : ℝ → ℝ} (hw : Tendsto (fun h => w h / h^d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (a b : ℝ) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∀ᵐ e ∂B.μ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x y, |x-y| ≤ w h →
      let X := (B.F x - B.F e) / h^d
      let Y := (B.F y - B.F e) / h^d
      ((x ∈ Icc a b ↔ y ∈ Icc a b) ∧ |X-Y| < η) ∨ R < |X| ∧ R < |Y| := by
  filter_upwards [B.regular,origin_ne B a,origin_ne B b] with e he ha hb
  obtain ⟨hr,he⟩ := he
  let C := (R+2)/B.ρ e
  have hC : 0 < C := by unfold C; positivity
  have hCR : C * B.ρ e = R+2 := div_mul_cancel₀ _ hr.ne'
  let t := min (η/4) (1/2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := min_le_right _ _
  have ht'' : t ≤ η/4 := min_le_left _ _
  have hl : Tendsto (fun h : ℝ => C*h^d) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp (scale_limit hd)).1.const_mul C
  have hw' : Tendsto (fun h => w h / h^d * B.ρ e) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using hw.mul_const (B.ρ e)
  filter_upwards [(scale_limit hd).eventually (local_linearity he hC ht),
    hl.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr ha))),
    hl.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hb))),
    hw'.eventually (gt_mem_nhds ht),self_mem_nhdsWithin] with h hh hha hhb ht0 hp
  have hpos := pow_pos (show 0 < h from hp) d
  let z (x : ℝ) := (x-e) * B.ρ e / h^d
  let u (x : ℝ) := (B.F x - B.F e) / h^d
  intro x y hxy
  have hdiff : |z x - z y| < t := by
    unfold z
    rw [← sub_div,← sub_mul,sub_sub_sub_cancel_right,abs_div,abs_of_pos hpos,abs_mul,
      abs_of_pos hr,mul_div_right_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hxy hpos.le) hr.le) ht0
  have hn (x) (hx : |u x| ≤ R) : |z x| ≤ R+t := by
    rcases offset_alternative B.mono hr hpos hC hCR ht' hh x with hx'|hx'
    · change |u x - z x| ≤ t at hx'
      linarith [show |z x| ≤ |u x - z x| + |u x| by
        simpa [abs_sub_comm (z x) (u x)] using abs_sub_le (z x) (u x) 0]
    · exfalso
      exact hx.not_gt (lt_trans (by linarith : R < R+1) hx'.1)
  have hc (x) (hx : |z x| ≤ R+2) : |x-e| ≤ C*h^d := by
    unfold z at hx
    rw [abs_div,abs_of_pos hpos,abs_mul,abs_of_pos hr,div_le_iff₀ hpos,← hCR,
      mul_right_comm C] at hx
    exact le_of_mul_le_mul_right hx hr
  by_cases hfar : R < |u x| ∧ R < |u y|
  · exact Or.inr hfar
  have hclose : |z x| ≤ R+2 ∧ |z y| ≤ R+2 := by
    have h1 : |z x| ≤ |z x - z y| + |z y| := by simpa using abs_sub_le (z x) (z y) 0
    have h2 : |z y| ≤ |z x - z y| + |z x| := by
      simpa [abs_sub_comm (z y) (z x)] using abs_sub_le (z y) (z x) 0
    rcases not_and_or.mp hfar with h|h
    · have h3 := hn x (le_of_not_gt h)
      constructor <;> linarith
    have h3 := hn y (le_of_not_gt h)
    constructor <;> linarith
  have hx := hc x hclose.1
  have hy := hc y hclose.2
  refine Or.inl ⟨endpoints hha hhb hx hy,?_⟩
  have hx' : |u x - z x| ≤ t := hh x hx
  have hy' : |u y - z y| ≤ t := hh y hy
  change |u x - u y| < η
  linarith only [hx',hy',hdiff,ht'',hη,abs_sub_le (u x) (z x) (u y),
    abs_sub_le (z x) (z y) (u y),abs_sub_comm (u y) (z y)]

end BerryTabor.Toroidal
