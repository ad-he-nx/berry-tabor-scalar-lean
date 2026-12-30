module

public import BerryTabor.CanonicalDoubleIntegrand
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section


/-! # Phase-space pairing in mixed coordinates -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

def pairing (S : E m × E m → ℝ) (t : ℝ) (a c : Input m → ℂ) (h : ℝ) (I J : E m) :=
  ∫ x, conj (state S t a h I x) * state S t c h J x

theorem pairing_iterated (S : E m × E m → ℝ) (ht : 0 < t)
    (a c : Input m → ℂ) (h : ℝ) (I J : E m) :
    (∫ x, ∫ η, ∫ v, joint S t a c h I J x η v) =
    ((t:ℂ)^m)⁻¹ * pairing S t a c h I J := by
  have he (x η : E m) :
      (∫ v, Left.wave (phase S t) c h (η - t • v,J) x) =
        ((t:ℂ)^m)⁻¹ * state S t c h J x := by
    let f (z : E m) := Left.wave (phase S t) c h (z,J) x
    have hu := Measure.integral_comp_smul_of_nonneg volume (fun z => f (η-z)) t
      (hR := ht.le)
    rw [integral_sub_left_eq_self,finrank_euclideanSpace_fin,Complex.real_smul,
      Complex.ofReal_inv,Complex.ofReal_pow] at hu
    exact hu
  simp only [joint,integral_const_mul,he,integral_mul_const,integral_conj]
  rw [pairing,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold state
  ring


theorem pair_swap (hs : ContDiff ℝ ∞ S) (ht : 0 < t)
    (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hca : HasCompactSupport a) (hcc : HasCompactSupport c)
    (h : ℝ) (I J : E m) :
    (∫ η, ∫ r : E m × E m, joint S t a c h I J r.2 η r.1) =
    ((t:ℂ)^m)⁻¹ * pairing S t a c h I J := by
  let f := joint S t a c h I J
  have hc' := joint_cont hs ha hc t h I J
  have hk := joint_compact S ht.ne' hca hcc h I J
  have hi : Integrable (fun w : (E m × E m) × E m => f w.1.1 w.1.2 w.2)
      ((volume.prod volume).prod volume) := by
    have hg : Continuous (fun w : (E m × E m) × E m => f w.1.1 w.1.2 w.2) :=
      hc'.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    apply hg.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (hk.image
      (show Continuous (fun w : Point m => ((w.1,w.2.1),w.2.2)) by fun_prop)) ?_
    intro r hr
    exact ⟨(r.1.1,r.1.2,r.2),subset_closure hr,rfl⟩
  have hs' : Integrable (Function.uncurry (fun x η => ∫ v, f x η v)) (volume.prod volume) :=
    hi.integral_prod_left
  rw [← pairing_iterated _ ht,integral_integral_swap hs']
  apply integral_congr_ae
  filter_upwards with η
  rw [Measure.volume_eq_prod,integral_prod_symm]
  · have hh : Continuous (fun r : E m × E m => f r.2 η r.1) :=
      hc'.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
    apply hh.integrable_of_hasCompactSupport
    let g (w : Point m) := (w.2.2,w.1)
    refine HasCompactSupport.of_support_subset_isCompact (hk.image
      (show Continuous g by unfold g; fun_prop)) ?_
    intro r hr
    exact ⟨(r.2,η,r.1),subset_closure hr,rfl⟩

end BerryTabor.Canonical

