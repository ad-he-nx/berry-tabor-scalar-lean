module

public import BerryTabor.PlaneError

@[expose] public section


/-! # A compact frequency band and the norm of the smoothing error -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d : ℕ} {a : Left.Data d → ℂ}

variable {Y : Type} [NormedAddCommGroup Y]
    {r : E d → Y} {k : E d → ℝ} {h : ℝ} {N : ℕ}

theorem square_integral (hr : MemLp r 2 volume) :
    ‖hr.toLp r‖ ^ 2 = ∫ s, ‖r s‖ ^ 2 := by
  have he : ‖hr.toLp r‖ = ‖hr.norm.toLp _‖ := by
    rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm _ hr.aestronglyMeasurable]
  rw [he,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hr.norm.coeFn_toLp] with s hs
  rw [hs,Real.inner_apply,sq]

theorem scaled_compact (kr : HasCompactSupport r) (hh : 0 < h) :
    HasCompactSupport (fun s => r (h • s)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (kr.image (show Continuous (fun x : E d => h⁻¹ • x) by fun_prop)) ?_
  intro s hs
  exact ⟨h • s,subset_closure hs,inv_smul_smul₀ hh.ne' s⟩

theorem scaled_mem (hr : Continuous r) (kr : HasCompactSupport r) (hh : 0 < h) :
    MemLp (fun s => r (h • s)) 2 volume :=
  (hr.comp (show Continuous (fun x : E d => h • x) by fun_prop)).memLp_of_hasCompactSupport
    (scaled_compact kr hh)

theorem scaled_bound (hr : Continuous r) (kr : HasCompactSupport r)
    (hk : Continuous k) (kk : HasCompactSupport k) (hh : 0 < h) (hle : h ≤ 1)
    (hb : ∀ s, ‖r s‖ ≤ h^(N+d) * ‖k s‖) :
    ‖(scaled_mem hr kr hh).toLp _‖ ≤ ‖(hk.memLp_of_hasCompactSupport (μ := volume) (p := 2) kk).toLp _‖ * h^N := by
  have hk2 : MemLp k 2 volume := hk.memLp_of_hasCompactSupport kk
  have hi : Integrable (fun s => ‖r (h • s)‖ ^ 2) :=
    (scaled_mem hr kr hh).integrable_norm_pow (by norm_num)
  have hj : Integrable (fun s => ‖k (h • s)‖ ^ 2) :=
    (scaled_mem hk kk hh).integrable_norm_pow (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [square_integral,mul_pow,square_integral]
  refine (integral_mono hi (hj.const_mul ((h ^ (N+d))^2)) (fun s => ?_)).trans ?_
  · simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hb (h • s)) 2
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg (μ := volume)
    (f := fun z => ‖k z‖ ^ 2) h (hR := hh.le),finrank_euclideanSpace_fin,smul_eq_mul]
  have h1 : h^d ≤ 1 := pow_le_one₀ hh.le hle
  calc
    _ = h^d * ((∫ s, ‖k s‖ ^ 2) * (h^N)^2) := by
      rw [pow_add]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h1

end BerryTabor.Canonical.Transport.Plane
