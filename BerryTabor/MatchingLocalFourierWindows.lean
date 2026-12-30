module

public import BerryTabor.MatchingLocalFourierCotangent
public import BerryTabor.ConcentrationHarmonicSynthesis
public import BerryTabor.ConcentrationHarmonicLocal

@[expose] public section


/-!
# Smooth angular partitions with small character oscillations

A finite set of characters determines a continuous squared distance to
each center. Its Euclidean lift is smooth. Smooth scalar cutoffs and
normalization give a square partition subordinate to these neighborhoods.
-/
noncomputable section
namespace BerryTabor.Toroidal
open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff Classical

variable {d : ℕ} {K : Type} [Fintype K]

structure Windows (d : ℕ) (K : Type) [Fintype K] where
  center : K → Angle d
  cut : K → SquareCut (Angle d)
  square : ∀ t, ∑ j, (cut j).val t ^ 2 = 1
  smooth : ∀ j, ContDiff ℝ ∞ ((cut j).val ∘ project)

namespace Windows

def Fine (B : Windows d K) (S : Finset (Label d)) (r : ℝ) :=
  ∀ j t, (B.cut j).val t ≠ 0 → ∀ k ∈ S,
    ‖mFourier k t - mFourier k (B.center j)‖ ≤ r

def distance (S : Finset (Label d)) (t x : Angle d) :=
  ∑ k ∈ S, ‖mFourier k x - mFourier k t‖ ^ 2

theorem distance_continuous (S : Finset (Label d)) (t : Angle d) :
    Continuous (distance S t) :=
  continuous_finsetSum _ fun _ _ => ((ContinuousMap.continuous _).sub continuous_const).norm.pow _

theorem character_smooth (k : Label d) : ContDiff ℝ ∞ ((mFourier k) ∘ project) := by
  simp only [Function.comp_def,mFourier,project,ContinuousMap.coe_mk,fourier_coe_apply]
  apply contDiff_prod
  intro i _
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_apply ℝ (fun _ => ℝ) i))).div_const _).cexp

theorem distance_smooth (S : Finset (Label d)) (t : Angle d) :
    ContDiff ℝ ∞ (distance S t ∘ project) :=
  ContDiff.sum (f := fun k y => ‖mFourier k (project y) - mFourier k t‖^2)
    fun k _ => ((character_smooth k).sub contDiff_const).norm_sq ℂ

theorem exists_fine (S : Finset (Label d)) {r : ℝ} (hr : 0 < r) :
    ∃ (I : Type) (_ : Fintype I) (B : Windows d I), B.Fine S r := by
  let U (t : Angle d) := {x | distance S t x < r^2}
  have ho (t) : IsOpen (U t) := isOpen_lt (distance_continuous _ _) continuous_const
  have hc : univ ⊆ ⋃ t, U t := by
    intro x _
    refine mem_iUnion.mpr ⟨x,?_⟩
    change distance S x x < r^2
    simpa [distance] using sq_pos_of_pos hr
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let b (i : ↥s) (x : Angle d) := Real.smoothTransition (r^2 - distance S i.val x)
  let g (x : Angle d) := ∑ i, b i x ^ 2
  have hb (i : ↥s) : ContDiff ℝ ∞ (b i ∘ project) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (distance_smooth S i.val))
  have hg : ContDiff ℝ ∞ (g ∘ project) :=
    ContDiff.sum (f := fun i y => b i (project y)^2) fun i _ => (hb i).pow 2
  have hp (x) : 0 < g x := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨⟨i,hi⟩,Finset.mem_univ _,sq_pos_of_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr hx))⟩
  let χ (i : ↥s) (x : Angle d) := b i x / Real.sqrt (g x)
  have hc (i) : ContDiff ℝ ∞ (χ i ∘ project) :=
    (hb i).div (hg.sqrt (fun _ => (hp _).ne')) (fun _ => (Real.sqrt_pos.mpr (hp _)).ne')
  have hχ (i) : Measurable (χ i) :=
    (((project_open d).isQuotientMap (project_continuous d) (project_surjective d)).continuous_iff.mpr
      (hc i).continuous).measurable
  have hsquare (x) : ∑ i, χ i x ^ 2 = 1 := by
    simp only [χ,div_pow,Real.sq_sqrt (hp x).le,← Finset.sum_div]
    exact div_self (hp x).ne'
  have hu (i x) : |χ i x| ≤ 1 := by
    have := Finset.single_le_sum (f := fun j => χ j x ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa only [abs_one] using (sq_le_sq.mp (show χ i x ^ 2 ≤ 1^2 by
      rwa [one_pow,← hsquare x]))
  refine ⟨↥s,inferInstance,⟨Subtype.val,fun i => ⟨χ i,hχ i,hu i⟩,hsquare,hc⟩,?_⟩
  intro i x hx k hk
  have ht : distance S i.val x < r^2 := by
    by_contra! h
    apply hx
    change b i x / _ = 0
    unfold b
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),zero_div]
  exact (sq_le_sq₀ (norm_nonneg _) hr.le).mp
    ((Finset.single_le_sum (f := fun n => ‖mFourier n x - mFourier n i.val‖^2)
      (fun _ _ => sq_nonneg _) hk).trans ht.le)

end Windows
end BerryTabor.Toroidal
