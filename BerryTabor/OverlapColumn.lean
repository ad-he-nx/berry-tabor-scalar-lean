module

public import BerryTabor.OverlapFinite
public import BerryTabor.CanonicalScale

@[expose] public section


/-! # The mixed scalar integral of two physical columns -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Integral
open MeasureTheory Set Filter Topology Stationary Toroidal
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ}

theorem integrate_order (f : Integration d → ℂ) (hc : Continuous f) (hk : HasCompactSupport f) :
    (∫ v, f v) = ∫ x, ∫ η, ∫ ξ, f (η,x,ξ) := by
  let g (v : (E d × E d) × E d) := f (v.1.1,v.1.2,v.2)
  have hi : Integrable g ((volume.prod volume).prod volume) := by
    have hg : Continuous g := hc.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    apply hg.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (hk.image
      (show Continuous (fun w : Integration d => ((w.1,w.2.1),w.2.2)) by fun_prop)) ?_
    intro r hr
    exact ⟨(r.1.1,r.1.2,r.2),subset_closure hr,rfl⟩
  have hs : Integrable (Function.uncurry (fun η x => ∫ ξ, f (η,x,ξ))) (volume.prod volume) :=
    hi.integral_prod_left
  have hh : Integrable f (volume : Measure (Integration d)) := hc.integrable_of_hasCompactSupport hk
  rw [Measure.volume_eq_prod] at hh
  rw [← integral_integral_swap hs,Measure.volume_eq_prod,integral_prod f hh]
  apply integral_congr_ae
  filter_upwards with η
  rw [Measure.volume_eq_prod,integral_prod]
  have hu : Continuous (fun z : E d × E d => f (η,z)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  apply hu.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (hk.image continuous_snd) ?_
  exact fun z hz => ⟨(η,z),subset_closure hz,rfl⟩

def scale (d : ℕ) (t s : ℝ) : ℂ :=
  ((Real.sqrt (t^d))⁻¹ * (Real.sqrt (s^d))⁻¹ : ℝ)

theorem scales {t s h : ℝ} (ht : 0 < t) (hs : 0 < s) (hh : 0 < h) :
    conj (columnScale d t h) * columnScale d s h = scale d t s / (h:ℂ)^d := by
  rw [columnScale,columnScale,scale,Complex.conj_ofReal,← Complex.ofReal_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_div]
  congr 1
  rw [mul_pow,mul_pow,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity : 0 ≤ s^d)]
  rw [mul_inv,mul_inv,div_eq_mul_inv]
  calc
    _ = (Real.sqrt (t^d))⁻¹ * (Real.sqrt (s^d))⁻¹ *
        ((Real.sqrt (h^d))^2)⁻¹ := by rw [← inv_pow]; ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

def delta (φ ψ : Integration d → ℝ) (u : Arena d) :=
  (2 * Real.pi) * ψ (u.2.2.1,u.2.2.2,u.1.2.2) -
  (2 * Real.pi) * φ (u.2.2.1,u.2.1,u.1.2.1)

def product (a b : Input d → ℂ) (t s : ℝ) (u : Arena d) :=
  scale d t s * (conj (a (u.1.1,u.2.2.1,u.2.1,u.1.2.1)) *
    b (u.1.1,u.2.2.1,u.2.2.2,u.1.2.2))

theorem delta_smooth {φ ψ : Integration d → ℝ} (hp : ContDiff ℝ ∞ φ)
    (hq : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (delta φ ψ) := by
  unfold delta
  fun_prop

theorem product_smooth {a b : Input d → ℂ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (t s : ℝ) : ContDiff ℝ ∞ (product a b t s) := by
  exact contDiff_const.mul ((Complex.conjCLE.contDiff.comp
    (ha.comp (by fun_prop))).mul (hb.comp (by fun_prop)))

theorem product_compact {a b : Input d → ℂ} (ha : HasCompactSupport a)
    (hb : HasCompactSupport b) (t s : ℝ) : HasCompactSupport (product a b t s) := by
  let R (u : Input d × Input d) : Arena d :=
    ((u.1.1,u.1.2.2.2,u.2.2.2.2),u.1.2.2.1,u.1.2.1,u.2.2.2.1)
  refine HasCompactSupport.of_support_subset_isCompact
    ((ha.prod hb).image (show Continuous R by unfold R; fun_prop)) ?_
  intro u hu
  let x := (u.1.1,u.2.2.1,u.2.1,u.1.2.1)
  let y := (u.1.1,u.2.2.1,u.2.2.2,u.1.2.2)
  have he : conj (a x) * b y ≠ 0 := right_ne_zero_of_mul hu
  have hx : a x ≠ 0 := fun h => (left_ne_zero_of_mul he) (by rw [h,map_zero])
  exact ⟨(x,y),⟨subset_closure hx,subset_closure (right_ne_zero_of_mul he)⟩,rfl⟩

end BerryTabor.Canonical.Transport.Integral
