module

public import BerryTabor.Volume
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section


/-! # The band count from compactly supported smooth trace tests -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open scoped ContDiff

def SpectralBand.trace (S : SpectralBand) (f : ℝ → ℝ) :=
  ∑' k, f (S.energy k)

lemma SpectralBand.trace_indicator (S : SpectralBand) :
    S.trace (S.J.indicator 1) = S.read.size := by
  have he (k : S.K) (hk : k ∉ S.labels) : S.J.indicator (1 : ℝ → ℝ) (S.energy k) = 0 :=
    indicator_of_notMem (mt (S.mem k).mpr hk) _
  rw [trace, tsum_eq_sum he]
  have hi : ∑ k ∈ S.labels, S.J.indicator (1 : ℝ → ℝ) (S.energy k) =
      ∑ _k ∈ S.labels, (1:ℝ) :=
    Finset.sum_congr rfl fun k hk => indicator_of_mem ((S.mem k).mp hk) _
  rw [hi]
  rw [SpectralBand.read, Spectrum.size, Fintype.card_coe]
  simp

lemma SpectralBand.indicator_summable (S : SpectralBand) :
    Summable fun k => S.J.indicator (1 : ℝ → ℝ) (S.energy k) :=
  summable_of_ne_finset_zero (s := S.labels) fun k hk =>
    indicator_of_notMem (mt (S.mem k).mpr hk) _

/-- Smooth trace form of the semiclassical Weyl input. The measure μ is
the projected phase volume on the whole energy axis. -/
structure TraceLaw (V : PhaseBand) (d : ℕ) (S : ℝ → SpectralBand) where
  μ : Measure ℝ
  [finite : IsLocallyFiniteMeasure μ]
  restrict : μ.restrict (Icc V.a V.b) = V.ν
  band : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc V.a V.b
  trace : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ᶠ h : ℝ in 𝓝[>] 0, Summable fun k => f ((S h).energy k)) ∧
    Tendsto (fun h => h^d * (S h).trace f) (𝓝[>] (0:ℝ)) (𝓝 (∫ x, f x ∂μ))

attribute [instance] TraceLaw.finite

namespace TraceLaw
variable {V : PhaseBand} {d : ℕ} {S : ℝ → SpectralBand} (T : TraceLaw V d S)

def mid (V : PhaseBand) := (V.a + V.b)/2
def radius (V : PhaseBand) := (V.b - V.a)/2

lemma closed (V : PhaseBand) : Metric.closedBall (mid V) (radius V) = Icc V.a V.b := by
  rw [Real.closedBall_eq_Icc,mid,radius]
  congr 1 <;> ring

lemma inside (V : PhaseBand) : Metric.ball (mid V) (radius V) = Ioo V.a V.b := by
  rw [Real.ball_eq_Ioo,mid,radius]
  congr 1 <;> ring


lemma limit (hac : V.ν ≪ volume) (f : ℕ → ContDiffBump (mid V))
    (hi : Tendsto (fun n => (f n).rIn) atTop (𝓝 (radius V)))
    (ho : Tendsto (fun n => (f n).rOut) atTop (𝓝 (radius V))) :
    Tendsto (fun n => ∫ x, f n x ∂T.μ) atTop (𝓝 V.mass) := by
  let J := Icc V.a V.b
  let B := Metric.closedBall (mid V) (radius V + 1)
  have he : ∀ᵐ x ∂T.μ, x ∈ J → x ∈ Ioo V.a V.b := by
    apply (ae_restrict_iff' measurableSet_Icc).mp
    rw [T.restrict]
    filter_upwards [V.support,hac.ae_le Ioo_ae_eq_Icc] with x hx h'
    exact h'.mpr hx
  have ht : ∀ᵐ x ∂T.μ, Tendsto (fun n => f n x) atTop
      (𝓝 (J.indicator (1 : ℝ → ℝ) x)) := by
    filter_upwards [he] with x hx
    apply tendsto_const_nhds.congr'
    by_cases h : x ∈ J
    · have h' := hx h
      rw [← inside, Metric.mem_ball] at h'
      filter_upwards [hi.eventually (lt_mem_nhds h')] with n hn
      rw [indicator_of_mem h,(f n).one_of_mem_closedBall (Metric.mem_closedBall.mpr (le_of_lt hn))]
      rfl
    · have h' : radius V < dist x (mid V) := lt_of_not_ge (fun hh => h
        (by unfold J; rw [← closed]; exact Metric.mem_closedBall.mpr hh))
      filter_upwards [ho.eventually (gt_mem_nhds h')] with n hn
      rw [indicator_of_notMem h,(f n).zero_of_le_dist (le_of_lt hn)]
  have hb : ∀ᶠ n in atTop, ∀ᵐ x ∂T.μ, ‖f n x‖ ≤ B.indicator (1 : ℝ → ℝ) x := by
    filter_upwards [ho.eventually (gt_mem_nhds (show radius V < radius V + 1 by linarith))]
      with n hn
    refine .of_forall fun x => ?_
    by_cases h : x ∈ B
    · rw [indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (f n).nonneg]
      exact (f n).le_one
    · have hx : radius V + 1 < dist x (mid V) := lt_of_not_ge (fun hh =>
        h (Metric.mem_closedBall.mpr hh))
      rw [indicator_of_notMem h,(f n).zero_of_le_dist ((le_of_lt hn).trans hx.le),norm_zero]
  have hiB : Integrable (B.indicator (1 : ℝ → ℝ)) T.μ :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hem : (∫ x, J.indicator (1 : ℝ → ℝ) x ∂T.μ) = V.mass := by
    rw [integral_indicator_one measurableSet_Icc,PhaseBand.mass,← T.restrict,
      measureReal_restrict_apply_univ]
  rw [← hem]
  exact tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n => (f n).continuous.aestronglyMeasurable) hb hiB ht


include T in
theorem weyl (hac : V.ν ≪ volume) :
    Weyl d (fun h => (S h).read) V.mass := by
  have hr : 0 < radius V := half_pos (sub_pos.mpr (V.cumulative hac).lt)
  let t := fun n : ℕ => radius V / 2 * (1 / ((n:ℝ)+1))
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have hs (n : ℕ) : t n < radius V :=
    (mul_le_of_le_one_right (half_pos hr).le ((div_le_one (by positivity)).mpr (by simp))).trans_lt (half_lt_self hr)
  have hz : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (radius V / 2)
  let f : ℕ → ContDiffBump (mid V) :=
    fun n => ⟨radius V - t n, radius V,sub_pos.mpr (hs n),sub_lt_self _ (ht n)⟩
  let g : ℕ → ContDiffBump (mid V) :=
    fun n => ⟨radius V,radius V + t n,hr,lt_add_of_pos_right _ (ht n)⟩
  have hf := T.limit hac f (by simpa using (tendsto_const_nhds (x := radius V)).sub hz)
    tendsto_const_nhds
  have hg := T.limit hac g tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := radius V)).add hz)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨n,hn⟩ := (hf.eventually (lt_mem_nhds hl)).exists
    obtain ⟨hi,hlim⟩ := T.trace (f n) (f n).contDiff (f n).hasCompactSupport
    filter_upwards [hlim.eventually (lt_mem_nhds hn),hi,T.band,self_mem_nhdsWithin]
      with h hh hsum hJ hp
    change 0 < h at hp
    apply lt_of_lt_of_le hh
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le d)
    rw [← SpectralBand.trace_indicator]
    apply hsum.tsum_le_tsum _ (S h).indicator_summable
    intro k
    by_cases hk : (S h).energy k ∈ (S h).J
    · rw [indicator_of_mem hk]; exact (f n).le_one
    rw [indicator_of_notMem hk]
    rw [hJ, ← closed,Metric.mem_closedBall] at hk
    exact ((f n).zero_of_le_dist (lt_of_not_ge hk).le).le
  · intro l hl
    obtain ⟨n,hn⟩ := (hg.eventually (gt_mem_nhds hl)).exists
    obtain ⟨hi,hlim⟩ := T.trace (g n) (g n).contDiff (g n).hasCompactSupport
    filter_upwards [hlim.eventually (gt_mem_nhds hn),hi,T.band,self_mem_nhdsWithin]
      with h hh hsum hJ hp
    change 0 < h at hp
    apply lt_of_le_of_lt _ hh
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le d)
    rw [← SpectralBand.trace_indicator]
    apply (S h).indicator_summable.tsum_le_tsum _ hsum
    intro k
    by_cases hk : (S h).energy k ∈ (S h).J
    · rw [indicator_of_mem hk]
      rw [hJ, ← closed] at hk
      exact ((g n).one_of_mem_closedBall hk).ge
    rw [indicator_of_notMem hk]
    exact (g n).nonneg

end TraceLaw
end BerryTabor
