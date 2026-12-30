module

public import BerryTabor.MatchingLocalFourierRight
public import BerryTabor.MatchingLocalFourierGain

@[expose] public section


/-!
# Smooth plane-wave tests on one configuration torus

A smooth localization of a plane wave is in every temperate Fourier
domain. Its image under left quantization is the usual Fourier series
over the input frequencies, evaluated in L².
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instPlaneCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instPlaneProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

open scoped ComplexConjugate

def testCoeff (f : SquareCut (Angle d)) (k : Label d) :=
  mFourierCoeff (fun t => (f.val t:ℂ)) k

theorem testCoeff_neg (f : SquareCut (Angle d)) (k : Label d) :
    conj (testCoeff f (-k)) = testCoeff f k := by
  simp only [testCoeff,mFourierCoeff,neg_neg,← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [mFourier_neg]

def plane (f : SquareCut (Angle d)) (n : Label d) : Vec d :=
  f.op volume (mFourierBasis n)

theorem plane_coeff (f : SquareCut (Angle d)) (n l : Label d) :
    coeff (plane f n) l = testCoeff f (l-n) := by
  simp only [plane,coeff,L2.inner_def,testCoeff,mFourierCoeff]
  apply integral_congr_ae
  filter_upwards [f.op_apply (mFourierBasis n),coeFn_mFourierLp 2 n,
    coeFn_mFourierLp 2 l] with t ht hn hl
  rw [ht,coe_mFourierBasis,hn,hl,neg_sub,sub_eq_add_neg,mFourier_add,
    mFourier_neg]
  simp only [RCLike.inner_apply',smul_eq_mul]
  ring

theorem plane_summable {p : Point d → ℝ} (hp : Temperate p) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (f : SquareCut (Angle d)) (hf : ContDiff ℝ ∞ (f.val ∘ project)) (n : Label d) :
    Summable fun k => ‖coeff (plane f n) k‖ * p (latticePoint h k) := by
  obtain ⟨N,C,hC,hc⟩ := hp.lattice_growth
  apply (Equiv.addLeft n).summable_iff.mp
  have he : Summable (fun k => ‖testCoeff f k‖ * freq k ^ N) :=
    weighted_series (g := asComplex f hf) (Complex.ofRealCLM.contDiff.comp hf) N
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (hp.pos _).le) ?_
    (he.mul_right (C * p (latticePoint h n)))
  intro k
  simp only [Function.comp_apply,show Equiv.addLeft n k = n+k from rfl,plane_coeff,add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left (hc h hh hh' k n) (norm_nonneg _)).trans_eq (by ring)

theorem plane_diagonal {p : Point d → ℝ} (hp : Temperate p) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (f : SquareCut (Angle d)) (hf : ContDiff ℝ ∞ (f.val ∘ project)) (n : Label d) :
    ∃ z, Diagonal p h (plane f n) z := by
  classical
  let c (k : Label d) := (p (latticePoint h k):ℂ) * coeff (plane f n) k
  have hs : Summable (fun k => c k • mFourierBasis k) := by
    apply Summable.of_norm
    simpa only [c,norm_smul,mFourierBasis.orthonormal.norm_eq_one,norm_mul,
      Complex.norm_of_nonneg (hp.pos _).le,mul_one,one_mul,mul_comm] using plane_summable hp hh hh' f hf n
  refine ⟨_,fun k => (coeff_sum hs.hasSum k).unique ?_⟩
  have he : coeff (c k • mFourierBasis k) k = c k := by
    rw [coeff,inner_smul_right,orthonormal_iff_ite.mp mFourierBasis.orthonormal,ite_eq_left rfl,mul_one]
  change HasSum _ (c k)
  rw [← he]
  apply hasSum_single k
  intro l hl
  rw [coeff,inner_smul_right,orthonormal_iff_ite.mp mFourierBasis.orthonormal,ite_eq_right (Ne.symm hl),mul_zero]

def planeOutput (a : Point d → Angle d → ℂ) (ha : ∀ ξ, Continuous (a ξ))
    (h : ℝ) (v : Vec d) (k : Label d) : Vec d :=
  coeff v k • product (mFourierBasis k) ⟨a (latticePoint h k),ha _⟩

theorem planeOutput_coeff (a : Point d → Angle d → ℂ) (ha : ∀ ξ, Continuous (a ξ))
    (h : ℝ) (v : Vec d) (k l : Label d) :
    coeff (planeOutput a ha h v k) l =
      mFourierCoeff (a (latticePoint h k)) (l-k) * coeff v k := by
  unfold planeOutput
  rw [mul_comm]
  refine (inner_smul_right _ _ _).trans (congrArg (coeff v k * ·) ?_)
  rw [L2.inner_def,mFourierCoeff]
  apply integral_congr_ae
  filter_upwards [product_apply (mFourierBasis k) ⟨a (latticePoint h k),ha _⟩,
    coeFn_mFourierLp 2 k,coeFn_mFourierLp 2 l] with t ht hk hl
  rw [ht,coe_mFourierBasis,hk,hl,neg_sub,sub_eq_add_neg,mFourier_add,mFourier_neg]
  simp only [RCLike.inner_apply',smul_eq_mul,ContinuousMap.coe_mk]
  ring

theorem planeOutput_entries {a : Point d → Angle d → ℂ} {ha : ∀ ξ, Continuous (a ξ)}
    {h : ℝ} {v y : Vec d} (hs : HasSum (planeOutput a ha h v) y) :
    Classical.Entries a h v y := by
  intro l
  have he := (Equiv.subLeft l).hasSum_iff.mpr (coeff_sum hs l)
  simpa only [Function.comp_def,Equiv.subLeft_apply,planeOutput_coeff,sub_sub_cancel] using he

theorem planeOutput_summable {a : Point d → Angle d → ℂ} {ha : ∀ ξ, Continuous (a ξ)}
    {p : Point d → ℝ} {C : ℝ} (hp : Temperate p) (hC : 0 ≤ C)
    (hb : ∀ ξ t, ‖a ξ t‖ ≤ C * p ξ)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (f : SquareCut (Angle d)) (hf : ContDiff ℝ ∞ (f.val ∘ project)) (n : Label d) :
    Summable (planeOutput a ha h (plane f n)) := by
  apply Summable.of_norm_bounded ((plane_summable hp hh hh' f hf n).mul_right C)
  intro k
  unfold planeOutput
  rw [norm_smul,mul_assoc,mul_comm (p _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let g : C(Angle d,ℂ) := ⟨a (latticePoint h k),ha _⟩
  have hg : ‖g‖ ≤ C*p (latticePoint h k) :=
    (ContinuousMap.norm_le _ (mul_nonneg hC (hp.pos _).le)).mpr (hb _)
  have he : ‖product (mFourierBasis k) g‖ ≤ ‖g‖ * ‖(mFourierBasis k : Vec d)‖ := by
    rw [← show ‖(‖g‖:ℂ) • (mFourierBasis k : Vec d)‖ = ‖g‖ * ‖(mFourierBasis k : Vec d)‖ by rw [norm_smul,Complex.norm_of_nonneg (norm_nonneg _)]]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [product_apply (mFourierBasis k) g,
      Lp.coeFn_smul (‖g‖:ℂ) (mFourierBasis k)] with t ht hs
    rw [ht,hs,Pi.smul_apply,norm_smul,Complex.norm_of_nonneg (norm_nonneg _),norm_mul]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (norm_nonneg _)
  rw [mFourierBasis.orthonormal.norm_eq_one,mul_one] at he
  exact he.trans hg

end BerryTabor.Toroidal.FourierLocal
