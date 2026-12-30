module

public import BerryTabor.MatchingLocalFourierKernel

@[expose] public section


/-!
# The left formula on general smooth chart vectors

Absolute summation over the input and cutoff frequencies proves
graph convergence of the smooth Fourier expansion after quantization.
The same coordinate remainder works on all test vectors.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instExtendCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instExtendProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

variable {a : Point d → Angle d → ℂ} {p : Point d → ℝ} {D h : ℝ}

def vector (u : C(Angle d,ℂ)) : Vec d := ContinuousMap.toLp 2 volume ℂ u

theorem vector_coeff (u : C(Angle d,ℂ)) (k : Label d) :
    coeff (vector u) k = mFourierCoeff u k := by
  rw [coeff,← HilbertBasis.repr_apply_apply,mFourierBasis_repr,mFourierCoeff,mFourierCoeff]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume u] with t ht
  rw [vector,ht]

theorem vector_summable (hp : Temperate p) (hh : 0 < h) (hh' : h ≤ 1) (u : C(Angle d,ℂ))
    (hu : ContDiff ℝ ∞ (u ∘ project)) :
    Summable fun n => ‖coeff (vector u) n‖ * p (latticePoint h n) := by
  obtain ⟨N,C,hC,hc⟩ := hp.lattice_growth
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (hp.pos _).le) ?_
    ((weighted_series hu N).mul_right (C * p (latticePoint h 0)))
  intro n
  rw [vector_coeff]
  have he := hc h hh hh' n 0
  rw [zero_add] at he
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (by ring)

theorem synthesis (v : Vec d) :
    HasSum (fun n => coeff v n • mFourierBasis n) v := by
  simpa only [coeff,HilbertBasis.repr_apply_apply] using mFourierBasis.hasSum_repr v

theorem plane_norm_bound (hp : Temperate p) (hD : 0 ≤ D) (ha : AngularBounds p D a)
    (v : Vec d) (k : Label d) :
    ‖planeOutput a ha.continuous h v k‖ ≤ ‖coeff v k‖ * (D*p (latticePoint h k)) := by
  unfold planeOutput
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let g : C(Angle d,ℂ) := ⟨a (latticePoint h k),ha.continuous _⟩
  have hg : ‖g‖ ≤ D*p (latticePoint h k) :=
    (ContinuousMap.norm_le _ (mul_nonneg hD (hp.pos _).le)).mpr (ha.bound _)
  refine le_trans ?_ hg
  rw [← show ‖(‖g‖:ℂ) • (mFourierBasis k : Vec d)‖ = ‖g‖ by
    rw [norm_smul,Complex.norm_of_nonneg (norm_nonneg _),
      mFourierBasis.orthonormal.norm_eq_one,mul_one]]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [product_apply (mFourierBasis k) g,
    Lp.coeFn_smul (‖g‖:ℂ) (mFourierBasis k)] with t ht hs
  rw [ht,hs,Pi.smul_apply,norm_smul,Complex.norm_of_nonneg (norm_nonneg _),norm_mul]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (norm_nonneg _)

set_option maxHeartbeats 450000 in
theorem left_sum (hp : Temperate p) (hD : 0 ≤ D) (ha : AngularBounds p D a)
    (hh : 0 < h) (hh' : h ≤ 1) (f : SquareCut (Angle d))
    (hf : ContDiff ℝ ∞ (f.val ∘ project)) (u : Vec d)
    (hu : Summable fun n => ‖coeff u n‖ * p (latticePoint h n)) :
    HasSum (fun n => coeff u n • left a h (plane f n)) (left a h (f.op volume u)) := by
  obtain ⟨N,C,hC,hc⟩ := hp.lattice_growth
  let B (k : Label d) := ‖testCoeff f k‖ * freq k ^ N
  have hb : Summable B :=
    weighted_series (g := asComplex f hf) (Complex.ofRealCLM.contDiff.comp hf) N
  have hB (k) : 0 ≤ B k := mul_nonneg (norm_nonneg _) (pow_nonneg
    (zero_le_one.trans (freq_ge _)) _)
  let F (z : Label d × Label d) := coeff u z.1 •
    planeOutput a ha.continuous h (plane f z.1) z.2
  have hs : Summable F := by
    let T (z : Label d × Label d) := (z.1,z.2-z.1)
    have ht : Function.Injective T := by
      rintro ⟨n,k⟩ ⟨m,l⟩ he
      simp only [T,Prod.mk.injEq] at he
      obtain ⟨rfl,hk⟩ := he
      rw [sub_left_inj.mp hk]
    have hb' := hu.mul_of_nonneg hb (fun _ => mul_nonneg (norm_nonneg _) (hp.pos _).le) hB
    refine Summable.of_norm_bounded ((hb'.comp_injective ht).mul_right (D*C)) ?_
    rintro ⟨n,k⟩
    simp only [F,norm_smul,Function.comp_apply,T,B]
    have hz := hc h hh hh' (k-n) n
    rw [add_sub_cancel] at hz
    refine (mul_le_mul_of_nonneg_left (plane_norm_bound hp hD ha _ _) (norm_nonneg _)).trans ?_
    rw [plane_coeff]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hz hD) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  have he (k) : HasSum (fun n => F (n,k)) (planeOutput a ha.continuous h (f.op volume u) k) := by
    have hu := coeff_sum ((f.op volume).hasSum (synthesis u)) k
    simp only [map_smul,coeff,inner_smul_right] at hu
    simpa only [F,planeOutput,plane,coeff,smul_smul] using!
      hu.smul_const (product (mFourierBasis k) ⟨a (latticePoint h k),ha.continuous _⟩)
  have he' (n) : HasSum (fun k => F (n,k)) (coeff u n • left a h (plane f n)) := by
    rw [left,dite_eq_left ha.continuous]
    have hhx := (hs.prod_factor n).hasSum
    simp only [F,tsum_const_smul''] at hhx
    exact hhx
  have hx := hs.hasSum.prod_fiberwise he'
  have hy := (Equiv.prodComm _ _).hasSum_iff.mpr hs.hasSum
  have hsum : left a h (f.op volume u) = ∑' z, F z := by
    rw [left,dite_eq_left ha.continuous]
    exact (hy.prod_fiberwise he).tsum_eq
  rw [hsum]
  exact hx

end BerryTabor.Toroidal.FourierLocal
