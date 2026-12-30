module

public import BerryTabor.DivisionCenterReduce
public import BerryTabor.DivisionColumn

@[expose] public section


/-! # Exact reduction of a normalized state over a prescribed action -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology MeasureTheory Critical Stationary
open scoped ContDiff

variable {d n m : ℕ} {S : E d × E d → ℝ} {a : Domain d → ℂ}
    {t : ℝ} {x : E d} {I : ℝ → E d}

theorem recovered_smooth (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (recover a) := by
  apply ha.comp (f := encode)
  unfold encode restore
  fun_prop

theorem recovered_compact (hk : HasCompactSupport a) : HasCompactSupport (recover a) :=
  (hk.image decode_cont).of_isClosed_subset (isClosed_tsupport _) (recover_support hk)

def emit (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (t h : ℝ) (J : E d) : PhysicalSpace d :=
  vector hs (recovered_smooth ha) (recovered_compact hk) t h J

theorem emit_ae (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (t h : ℝ) (J : E d) : ∀ᵐ y,
    emit hs ha hk t h J y = columnScale d t h *
      phaseIntegral (exponent S t) a h ((Bilinear.split d).symm (y,J)) := by
  have hb := recovered_smooth ha
  have hc := recovered_compact hk
  filter_upwards [Lp.coeFn_smul (columnScale d t h) (rawVector hs hb hc t h J),
    (state_mem hs hb hc t h J).coeFn_toLp] with y hy hy'
  rw [emit,vector,hy,Pi.smul_apply,rawVector,hy',smul_eq_mul,phaseIntegral_eq]

theorem emit_bounded (hs : ContDiff ℝ ∞ S) (ht : 0 < t)
    (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (hi : Tendsto I (𝓝[>] 0) (𝓝 x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖emit hs ha hk t h (I h)‖ ≤ B := by
  have hb := recovered_smooth ha
  have hc := recovered_compact hk
  obtain ⟨b,hb',hk',_,hf,_⟩ := pair_supported (q := 0) (p := 0) (z := 0) hs ht hb hb hc hc
  have hv : Tendsto (fun h => inner ℂ (emit hs ha hk t h (I h))
      (emit hs ha hk t h (I h))) (𝓝[>] 0) (𝓝 (∫ y, b (0,y,x,x))) := by
    refine (continuous_diagonal hb'.continuous hk' hi).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    symm
    simpa only [emit,pairedIntegral,sub_self,Bilinear.oscillation,Complex.ofReal_zero,
      mul_zero,zero_mul,zero_div,Complex.exp_zero,mul_one] using
      normalized_inner hs hb hc hb hc ht hh (I h) (I h) (hf h hh (I h) (I h))
  have hu := Real.continuous_sqrt.continuousAt.tendsto.comp hv.norm
  simp only [Function.comp_def,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    Real.sqrt_sq (norm_nonneg _),abs_of_nonneg (norm_nonneg _)] at hu
  exact ⟨Real.sqrt ‖∫ y, b (0,y,x,x)‖ + 1,by positivity,
    (hu.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h⟩

theorem emit_reduce (hs : ContDiff ℝ ∞ S)
    (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    {b : Domain d → ℂ} {g : Fin d → Domain d → ℂ}
    (hb : ContDiff ℝ ∞ b) (hkb : HasCompactSupport b)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hkg : ∀ i, HasCompactSupport (g i))
    {h : ℝ} (he : ∀ u : E (d+d),
        phaseIntegral (exponent S t) a h u =
        h * phaseIntegral (exponent S t) b h u +
        ∑ i, ((Bilinear.split d u).2 - x) i • phaseIntegral (exponent S t) (g i) h u)
    (J : E d) :
    emit hs ha hk t h J = h • emit hs hb hkb t h J +
      ∑ i, (J - x) i • emit hs (hg i) (hkg i) t h J := by
  let v i := emit hs (hg i) (hkg i) t h J
  let u := emit hs hb hkb t h J
  let w i := (J-x) i • v i
  apply Lp.ext
  filter_upwards [emit_ae hs ha hk t h J,emit_ae hs hb hkb t h J,
    Lp.coeFn_add (h • u) (∑ i, w i),Lp.coeFn_smul h u,
    Lp.coeFn_fun_finsetSum Finset.univ w,
    (eventually_all.mpr fun i => (Lp.coeFn_smul ((J-x) i) (v i)).and
      (emit_ae hs (hg i) (hkg i) t h J))] with y ha' hb' ht hv hw hy
  rw [ha',ht,Pi.add_apply,hw,hv,Pi.smul_apply,show u = emit hs hb hkb t h J from rfl,hb',
    he,ContinuousLinearEquiv.apply_symm_apply,mul_add,Finset.mul_sum]
  congr 1
  · rw [Complex.real_smul,mul_left_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold w
  rw [(hy i).1,Pi.smul_apply,show v i = emit hs (hg i) (hkg i) t h J from rfl,(hy i).2,
    mul_smul_comm]

end BerryTabor.Canonical.Division
