module

public import BerryTabor.MatchingLocalFourierWindows

@[expose] public section


/-!
# Angular Fourier series on localized L² vectors

The multiplier associated to a smooth cutoff is a sum of modulation
operators. Its coefficients are summable with any polynomial weight.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open Matching (TorusSpace)
open IntegralActions (lattice)
open scoped ContDiff Classical

local instance instSeriesCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instSeriesProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

abbrev Vec (d : ℕ) := TorusSpace (Fin d)

def freq (k : Label d) : ℝ := 1 + ‖(Angular.frequencies d).symm k‖

theorem freq_ge (k : Label d) : 1 ≤ freq k := le_add_of_nonneg_right (norm_nonneg _)

theorem weighted_series {g : C(Angle d,ℂ)} (hg : ContDiff ℝ ∞ (g ∘ project)) (N : ℕ) :
    Summable fun k => ‖mFourierCoeff g k‖ * freq k ^ N := by
  let u (_ : ℝ) (t : Angle d) := g t
  have hs : Angular.Smooth u := hg.comp contDiff_snd
  obtain ⟨B,hB,_,hb⟩ := hs.dominated 0 0 N
  refine (Angular.frequencies d).summable_iff.mp ?_
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _)
    (pow_nonneg (zero_le_one.trans (freq_ge _)) _)) ?_ hB
  intro n
  have hu := hb.self_of_nhds n 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at hu
  simp only [Function.comp_apply,freq,Equiv.symm_apply_apply]
  exact hu

theorem product_mem (v : Vec d) (g : C(Angle d,ℂ)) :
    MemLp (fun t => g t * v t) 2 volume := by
  have h := (Lp.memLp v).norm.const_mul ‖g‖
  refine h.mono' (g.continuous.measurable.mul
    (Lp.stronglyMeasurable v).measurable).aestronglyMeasurable ?_
  exact .of_forall fun t => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (norm_nonneg _))

def product (v : Vec d) (g : C(Angle d,ℂ)) : Vec d :=
  (product_mem v g).toLp _

theorem product_apply (v : Vec d) (g : C(Angle d,ℂ)) :
    ∀ᵐ t ∂volume, product v g t = g t * v t :=
  (product_mem v g).coeFn_toLp

def productLinear (v : Vec d) : C(Angle d,ℂ) →ₗ[ℂ] Vec d where
  toFun := product v
  map_add' f g := by
    apply Lp.ext
    filter_upwards [product_apply v (f+g),product_apply v f,product_apply v g,
      Lp.coeFn_add (product v f) (product v g)] with t h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.add_apply,ContinuousMap.add_apply,h₂,h₃,add_mul]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [product_apply v (c•f),product_apply v f,
      Lp.coeFn_smul c (product v f)] with t h₁ h₂ h₃
    rw [h₁,RingHom.id_apply,h₃,Pi.smul_apply,h₂,ContinuousMap.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_assoc]

def productCLM (v : Vec d) : C(Angle d,ℂ) →L[ℂ] Vec d :=
  (productLinear v).mkContinuous ‖v‖ fun g => by
    rw [mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [product_apply v g] with t ht
    change ‖product v g t‖ ≤ _
    rw [ht,norm_mul]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (norm_nonneg _)

def modulate (k : Label d) (v : Vec d) := product v (mFourier k)

theorem modulate_apply (k : Label d) (v : Vec d) :
    ∀ᵐ t ∂volume, modulate k v t = mFourier k t * v t := product_apply _ _

theorem modulate_norm (k : Label d) (v : Vec d) : ‖modulate k v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_sq,l2_sq]
  apply integral_congr_ae
  filter_upwards [modulate_apply k v] with t ht
  rw [ht,norm_mul,Angular.unit_norm,one_mul]

def coeff (v : Vec d) (k : Label d) := inner ℂ (mFourierBasis k) v

theorem modulate_coeff (u : Vec d) (n k : Label d) :
    coeff (modulate k u) n = coeff u (n-k) := by
  simp only [coeff,L2.inner_def,coe_mFourierBasis]
  apply integral_congr_ae
  filter_upwards [modulate_apply k u,coeFn_mFourierLp 2 n,
    coeFn_mFourierLp 2 (n-k)] with t ht hn hl
  rw [ht,hn,hl,sub_eq_add_neg,mFourier_add,mFourier_neg]
  simp only [RCLike.inner_apply',map_mul,starRingEnd_self_apply]
  ring

def asComplex (f : SquareCut (Angle d)) (hs : ContDiff ℝ ∞ (f.val ∘ project)) :
    C(Angle d,ℂ) :=
  ⟨fun t => f.val t,Complex.ofRealCLM.continuous.comp
    (((project_open d).isQuotientMap (project_continuous d) (project_surjective d)).continuous_iff.mpr
      hs.continuous)⟩

theorem cut_series (f : SquareCut (Angle d)) (hs : ContDiff ℝ ∞ (f.val ∘ project)) (v : Vec d) :
    HasSum (fun k => mFourierCoeff (asComplex f hs) k • modulate k v) (f.op volume v) := by
  let g := asComplex f hs
  have hu : ContDiff ℝ ∞ (g ∘ project) := Complex.ofRealCLM.contDiff.comp hs
  have hg : Summable (mFourierCoeff g) := .of_norm (by simpa using weighted_series hu 0)
  have he : productCLM v g = f.op volume v := by
    apply Lp.ext
    filter_upwards [product_apply v g,f.op_apply v] with t ht hu
    exact ht.trans hu.symm
  rw [← he]
  simpa only [map_smul] using! (productCLM v).hasSum (hasSum_mFourier_series_of_summable hg)

end BerryTabor.Toroidal.FourierLocal
