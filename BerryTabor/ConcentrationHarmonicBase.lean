module

public import BerryTabor.ConcentrationRapidLower
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section


/-!
# Integer frequencies and half-period translations

We use the unit torus with normalized Haar measure. For each nonzero
lattice mode a translation in a single angular coordinate changes the
sign of its Fourier character. The distance translated times the
Euclidean frequency is bounded by a dimension-dependent constant.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

abbrev Angle (d : ℕ) := UnitAddTorus (Fin d)

variable {d : ℕ}

def project (y : Point d) : Angle d := fun i => (y i : UnitAddCircle)

theorem project_add (x y : Point d) : project (x+y) = project x + project y :=
  funext fun i => AddCircle.coe_add 1 (x i) (y i)

theorem project_surjective (d : ℕ) : Function.Surjective (project (d := d)) := by
  intro t
  choose x hx using fun i => QuotientAddGroup.mk_surjective (t i)
  exact ⟨x,funext hx⟩

theorem project_continuous (d : ℕ) : Continuous (project (d := d)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)

theorem project_open (d : ℕ) : IsOpenMap (project (d := d)) := by
  let f (_ : Fin d) : ℝ → UnitAddCircle := fun x => x
  exact IsOpenMap.piMap (f := f) (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Eventually.of_forall fun _ _ => QuotientAddGroup.mk_surjective _)

theorem quotient_action (d : ℕ) :
    IsQuotientMap (Prod.map (id : Space d → Space d) (project (d := d))) :=
  ((show IsOpenMap (id : Space d → Space d) from fun s hs => by rwa [image_id]).prodMap (project_open d)).isQuotientMap
    (continuous_id.prodMap (project_continuous d))
    (Function.surjective_id.prodMap (project_surjective d))

def label (k : lattice d) : Label d := ((member k).mp k.property).choose

theorem label_coord (k : lattice d) (i : Fin d) :
    coord d k i = ((label k i : ℤ) : ℝ) :=
  congrFun ((member k).mp k.property).choose_spec i

theorem label_neg (k : lattice d) : label (-k) = -label k := by
  funext i
  have he : (label (-k) i : ℝ) = -(label k i : ℝ) := by
    rw [← label_coord,← label_coord,Submodule.coe_neg,map_neg]
    rfl
  exact_mod_cast he

def half (n : Label d) (i : Fin d) : Point d := Pi.single i ((1:ℝ)/2/n i)

theorem half_negate (n : Label d) (i : Fin d) (hi : n i ≠ 0) (t : Angle d) :
    mFourier n (t + project (half n i)) = -mFourier n t := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,project]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => AddCircle.fourier (n j) (t j)) (Finset.mem_univ i)]
  rw [half,Pi.single_eq_same,AddCircle.fourier_add_half_inv_index hi zero_lt_one,neg_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  simp

def factor (d : ℕ) := ‖(coord d).symm.toContinuousLinearMap‖

theorem half_period {k : lattice d} (hk : k ≠ 0) :
    ∃ v : Point d, ‖v‖ * ‖k‖ ≤ factor d ∧
      ∀ t : Angle d, mFourier (-label k) (t + project v) = -mFourier (-label k) t := by
  have hp : 0 < ‖coord d k‖ := norm_pos_iff.mpr fun h =>
    hk (Subtype.ext ((coord d).injective (h.trans (map_zero _).symm)))
  have ht : ∃ i : Fin d, coord d k i ≠ 0 := by
    by_contra! h
    exact hp.ne' (norm_eq_zero.mpr (funext h))
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun m => ‖coord d k m‖) ⟨i,Finset.mem_univ _⟩
  have he : ‖coord d k‖ = ‖coord d k j‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m => hj m (Finset.mem_univ _))
      (norm_le_pi_norm _ _)
  have he' : ‖coord d k‖ = |((-label k) j : ℝ)| := by
    rw [he,label_coord,Real.norm_eq_abs,Pi.neg_apply,Int.cast_neg,abs_neg]
  have hne : (-label k) j ≠ 0 := by
    intro hz
    rw [he',hz,Int.cast_zero,abs_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨half (-label k) j,?_,half_negate _ _ hne⟩
  have hb : ‖k‖ ≤ factor d * ‖coord d k‖ := by
    simpa [factor] using (coord d).symm.toContinuousLinearMap.le_opNorm (coord d k)
  apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
  rw [half,Pi.norm_single,Real.norm_eq_abs,abs_div,← he',abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hf : 0 ≤ factor d := norm_nonneg _
  field_simp
  linarith

end BerryTabor.Toroidal.Angular
