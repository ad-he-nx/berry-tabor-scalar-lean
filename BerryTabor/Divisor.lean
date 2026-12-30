module

public import BerryTabor.MatchingColumn
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section


/-! # A smooth homological multiplier, including at a zero frequency -/
noncomputable section
namespace BerryTabor.Symbol
open Filter Set Topology
open scoped ContDiff

def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def cut (t : ℝ) : ℝ := 1 - bump t
def scaled (δ : ℝ) (τ : ℕ) (r ξ : ℝ) : ℝ := cut (ξ*r^τ/δ)

lemma cut_range (x : ℝ) : cut x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr bump.le_one, sub_le_self _ bump.nonneg⟩

lemma cut_zero {t : ℝ} (ht : |t| ≤ 1) : cut t = 0 := by
  have he : t ∈ Metric.closedBall (0:ℝ) bump.rIn := by
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  rw [cut,bump.one_of_mem_closedBall he,sub_self]

lemma cut_one {t : ℝ} (ht : 2 ≤ |t|) : cut t = 1 := by
  have he : bump.rOut ≤ dist t 0 := by rwa [Real.dist_eq,sub_zero]
  rw [cut,bump.zero_of_le_dist he,sub_zero]

lemma scaled_even (δ : ℝ) (τ : ℕ) (r ξ : ℝ) :
    scaled δ τ r (-ξ) = scaled δ τ r ξ := by
  rw [scaled,scaled, neg_mul,neg_div,cut,cut,bump.neg]

lemma scaled_zero (δ : ℝ) (τ : ℕ) (r : ℝ) : scaled δ τ r 0 = 0 := by
  exact cut_zero (by simp)

lemma scaled_off {δ r ξ : ℝ} {τ : ℕ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (h : 2*δ < |ξ| * r^τ) : scaled δ τ r ξ = 1 := by
  apply cut_one
  rw [abs_div,abs_of_pos hδ,abs_mul,abs_of_nonneg (pow_nonneg hr _)]
  exact (le_div_iff₀ hδ).mpr h.le

lemma scaled_near {δ r ξ : ℝ} {τ : ℕ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (h : |ξ| * r^τ ≤ δ) : scaled δ τ r ξ = 0 := by
  apply cut_zero
  rw [abs_div,abs_of_pos hδ,abs_mul,abs_of_nonneg (pow_nonneg hr _)]
  exact (div_le_one hδ).mpr h


/-- This also applies with extra smooth parameters included in E. -/
theorem smooth_solve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → ℂ} {ξ : E → ℝ} (hq : ContDiff ℝ ∞ q) (hξ : ContDiff ℝ ∞ ξ)
    (δ r : ℝ) (τ : ℕ) :
    ContDiff ℝ ∞ (fun x => Matching.generator (q x) (ξ x) (scaled δ τ r (ξ x))) := by
  let f := fun x => ξ x * r^τ / δ
  have hf : ContDiff ℝ ∞ f := (hξ.mul contDiff_const).div_const _
  have hc : ContDiff ℝ ∞ (fun x => scaled δ τ r (ξ x)) :=
    contDiff_const.sub (bump.contDiff.comp hf)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : ξ x = 0
  · have hh : f x = 0 := by simp [f,hx]
    have he := (hf.continuous.tendsto x).eventually
      (Ioo_mem_nhds (show -1 < f x by rw [hh]; norm_num) (show f x < 1 by rw [hh]; norm_num))
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    have hz : scaled δ τ r (ξ y) = 0 := cut_zero (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
    simp [Matching.generator,hz]
  unfold Matching.generator
  apply ContDiffAt.mul
  · simp only [div_eq_mul_inv]
    have hh : ContDiff ℝ ∞ (fun x => Complex.I * (ξ x : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hξ)
    exact hq.contDiffAt.mul (hh.contDiffAt.inv
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)))
  · exact (Complex.ofRealCLM.contDiff.comp hc).contDiffAt

end BerryTabor.Symbol
