module

public import BerryTabor.RareCriticalRegular

@[expose] public section


/-!
# A crude polynomial norm bound before stationary phase

Only the L¹ size of the test-vector pairing in the passive
coordinates is used. It may have an arbitrary fixed polynomial
loss. No oscillation is used in this estimate.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Critical

open Nonstationary (wave osc wave_norm Variables)

variable {m n : ℕ} {a : Param n m → ℂ} {O : Set (Base n m)}

theorem Smooth.bound (ha : Smooth O a) (φ : Base n m → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Icc (0:ℝ) 1, ∀ x, ‖phaseIntegral φ a h x‖ ≤ B := by
  obtain ⟨K,_,hk,ht⟩ := ha.compact
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hk).exists_bound_of_continuousOn
    ha.smooth.continuous.continuousOn
  let D : Set (Variables m) := Prod.snd '' K
  have hc : IsCompact D := hk.image continuous_snd
  refine ⟨max C 0 * volume.real D,mul_nonneg (le_max_right _ _) measureReal_nonneg,?_⟩
  intro h hh x
  have hz (y : Variables m) (hy : y ∉ D) :
      slice a h x y * wave (fun z => φ (x,z)) h y = 0 := by
    rw [slice,ht (h,x,y) (fun hn => hy ⟨(x,y),hn,rfl⟩),zero_mul]
  rw [phaseIntegral,osc,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine norm_setIntegral_le_of_norm_le_const hc.measure_lt_top ?_
  intro y _
  rw [norm_mul,wave_norm,mul_one,slice]
  by_cases hx : (x,y) ∈ K
  · exact (hC (h,x,y) ⟨hh,hx⟩).trans (le_max_left _ _)
  rw [ht (h,x,y) hx,norm_zero]
  exact le_max_right _ _

namespace Regular

variable {F Y Z : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ops : Submodule ℂ (Polar.Map F Y)}
    {C : Channel F Y} {T : Polar.Map F Y} {σ : Z → ℂ} {M : ℕ}

def Channel.WeightBound (C : Channel F Y) (M : ℕ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 →
    Integrable (C.weight h u v) ∧ h^M * (∫ x, ‖C.weight h u v x‖) ≤ D

omit [InnerProductSpace ℂ F] [InnerProductSpace ℂ Y] in
theorem Channel.WeightBound.kernel_bound (hw : C.WeightBound M)
    {a : Param C.n C.m → ℂ} (ha : Smooth C.O a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 →
      h^M * ‖C.kernel a h u v‖ ≤ D := by
  obtain ⟨B,hB,hb⟩ := ha.bound C.phase
  obtain ⟨D,hD,hd⟩ := hw
  refine ⟨D*B,by positivity,?_⟩
  filter_upwards [hd,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h hd (hp : 0 < h) (hl : h < 1)
  intro u v hu hv
  obtain ⟨hi,he⟩ := hd u v hu hv
  have hh : ‖C.kernel a h u v‖ ≤ ∫ x, ‖C.weight h u v x‖ * B := by
    refine norm_integral_le_of_norm_le (hi.norm.mul_const B) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb h ⟨hp.le,hl.le⟩ x) (norm_nonneg _)
  rw [integral_mul_const] at hh
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hp.le _)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he hB)

def Weighted (M : ℕ) (ops : Submodule ℂ (Polar.Map F Y))
    (T : Polar.Map F Y) (σ : Z → ℂ) : Prop :=
  ∃ (N : ℕ) (p : Fin N → Branch ops σ) (E : Polar.Map F Y),
    Residual ops E ∧ Polar.small 0 E ∧ (∀ i, (p i).C.WeightBound M) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v,
      inner ℂ v (T h u) = (∑ i, (p i).C.kernel (p i).a h u v) + inner ℂ v (E h u)

theorem Weighted.covered (ht : Weighted M ops T σ) : Covered ops T σ := by
  obtain ⟨N,p,E,hE,_,_,hp⟩ := ht
  exact ⟨N,p,E,hE,hp⟩

theorem Weighted.bound (ht : Weighted M ops T σ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, h^M * ‖T h‖ ≤ D := by
  obtain ⟨N,p,E,_,hE,hw,hp⟩ := ht
  choose D hD hd using fun i => (hw i).kernel_bound (p i).smooth
  obtain ⟨B,hB,hb⟩ := hE.zero_bound
  refine ⟨(∑ i, D i)+B,add_nonneg (Finset.sum_nonneg fun i _ => hD i) hB,?_⟩
  filter_upwards [hp,eventually_all.mpr hd,hb,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with h hp hd hb (hh : 0 < h) (hl : h < 1)
  rw [← Real.norm_of_nonneg (pow_nonneg hh.le M),← norm_smul]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le
    (add_nonneg (Finset.sum_nonneg fun i _ => hD i) hB)
  intro u v hu hv
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_inner_symm,smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_right,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (pow_nonneg hh.le M),hp]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hh.le _)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hh.le _)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hd i _ _ hu hv
  · refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.le hl.le)).trans ?_
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hv,one_mul]
    simpa [hu] using ((E h).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg u))

end Regular
end BerryTabor.Critical
