module

public import BerryTabor.RareProbeSite
public import BerryTabor.ConcentrationAC

@[expose] public section


/-!
# The two-site exposure on a chart core

The actual coefficient vector is redrawn in two slots. The remaining
coordinates enter the principal term only through a constant intercept.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Probe.Chart
open Rare

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Chart d E) (q : Cell d)

def slopes (v : CoeffVector d) (x : E) :=
  ∑ i, (v (linearAxis i) : ℝ) * (C.coord i x - q.center i)

def restSlopes (v : CoeffVector d) (x : E) (k : Fin d) :=
  ∑ i ∈ Finset.univ.erase k, (v (linearAxis i) : ℝ) * (C.coord i x - q.center i)

lemma affine_constant (v : CoeffVector d) (x : E) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    C.affine q (insertConstant (v,u)) x = u + C.slopes q v x := by
  change (insertConstant (v,u) (constantAxis d) : ℝ) + _ = _
  rw [insertConstant_value v hu]
  congr 1

lemma affine_pair (k : Fin d) (v : CoeffVector d) (x : E) {z : ℝ × ℝ} (hz : inBox z) :
    C.affine q (insertPair k (v,z)) x =
      C.restSlopes q v x k + (z.2 + (C.coord k x - q.center k) * z.1) := by
  let w := insertPair k (v,z)
  change (w (constantAxis d) : ℝ) + (∑ i, (w (linearAxis i) : ℝ) *
    (C.coord i x - q.center i)) = _
  have he : (∑ i ∈ Finset.univ.erase k, (w (linearAxis i) : ℝ) *
      (C.coord i x - q.center i)) = C.restSlopes q v x k := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne := (Finset.mem_erase.mp hi).1
    unfold w
    rw [insertPair_else _ _ _ _ (by simp [linearAxis,constantAxis]) (by simp [linearAxis,hne])]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), he]
  unfold w
  rw [(insertPair_value k v hz).1,(insertPair_value k v hz).2]
  ring

lemma core_offset {x : E} (hx : C.Core q x) (k : Fin d) :
    |C.coord k x - q.center k| ≤ 1 := by
  have hh := hx.inside k
  have h1 := q.left_nonneg k
  have h2 := q.right_le k
  unfold Cell.center
  rw [abs_le]
  constructor <;> linarith

lemma affine_bound {x : E} (hx : C.Core q x) (v : CoeffVector d) :
    |C.affine q v x| ≤ 1 + d := by
  have hv (i : Axis d) : |(v i : ℝ)| ≤ 1 := abs_le.mpr (v i).property
  refine (abs_add_le _ _).trans (add_le_add (hv _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (i : Fin d) : |(v (.inl (some i)) : ℝ) * (C.coord i x - q.center i)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv _)).trans (C.core_offset q hx _)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

lemma affine_variation {x y : E} {s : ℝ} (hs : ∀ i, |C.coord i y - C.coord i x| ≤ s)
    (v : CoeffVector d) :
    |C.affine q v y - C.affine q v x| ≤ d * s := by
  unfold affine
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (i : Fin d) : |(v (.inl (some i)) : ℝ) * (C.coord i y - q.center i) -
      (v (.inl (some i)) : ℝ) * (C.coord i x - q.center i)| ≤ s := by
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.mpr (v (.inl (some i))).property)).trans (hs _)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

end BerryTabor.Probe.Chart

namespace BerryTabor.Probe
open Rare

variable {d : ℕ}

lemma vec_box (v : CoeffVector d) :
    vec v ∈ Icc (fun _ => -1) (fun _ => 1) :=
  ⟨fun i => (v i).property.1,fun i => (v i).property.2⟩

lemma vec_replace (k : Fin d) (v : CoeffVector d)
    {x y : ℝ × ℝ} (hx : inBox x) (hy : inBox y) :
    ‖vec (insertPair k (v,x)) - vec (insertPair k (v,y))‖ ≤
      |x.2-y.2| + |x.1-y.1| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  by_cases hi : i = constantAxis d
  · subst i
    unfold vec
    rw [(insertPair_value k v hx).1,(insertPair_value k v hy).1]
    exact le_add_of_nonneg_right (abs_nonneg _)
  by_cases hj : i = linearAxis k
  · subst i
    unfold vec
    rw [(insertPair_value k v hx).2,(insertPair_value k v hy).2]
    exact le_add_of_nonneg_left (abs_nonneg _)
  unfold vec
  rw [insertPair_else _ _ _ _ hi hj,insertPair_else _ _ _ _ hi hj,sub_self,abs_zero]
  positivity

lemma replace_diff {R : Parameters d → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ w ∈ Icc (fun _ => -1) (fun _ => 1), DifferentiableAt ℝ R w)
    (hb : ∀ w ∈ Icc (fun _ => -1) (fun _ => 1), ‖fderiv ℝ R w‖ ≤ D)
    (k : Fin d) (v : CoeffVector d) (x : ℝ × ℝ) (hx : inBox x) (y : ℝ × ℝ) (hy : inBox y) :
    |R (vec (insertPair k (v,x))) - R (vec (insertPair k (v,y)))| ≤
      D * (|x.2-y.2| + |x.1-y.1|) := by
  have ht := (convex_Icc (fun _ => -1) (fun _ => 1)).norm_image_sub_le_of_norm_fderiv_le
    hd hb (vec_box (insertPair k (v,y))) (vec_box (insertPair k (v,x)))
  rw [Real.norm_eq_abs] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (vec_replace k v hx hy) hD)

namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Chart d E) (q : Cell d)

/-- Proposed level with an arbitrary smooth order-h correction. -/
def level (h A : ℝ) (H : E → ℝ) (R : E → Parameters d → ℝ) (x : E)
    (v : CoeffVector d) : ℝ :=
  H x + A * C.affine q v x + h * R x (vec v)

/-- One coordinate with sufficient separation suffices for exposure.
The two derivative hypotheses are on the full real parameter cube. -/
def pairExposure {h A A₀ δ κ D : ℝ} {H : E → ℝ} {R : E → Parameters d → ℝ}
    {x y : E} (k : Fin d) (hx : C.Core q x) (hA : A₀ ≤ A)
    (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hk : κ * δ ≤ |C.coord k y - C.coord k x|)
    (hd : ∀ w ∈ Icc (fun _ => -1) (fun _ => 1), DifferentiableAt ℝ (R x) w)
    (hb : ∀ w ∈ Icc (fun _ => -1) (fun _ => 1), ‖fderiv ℝ (R x) w‖ ≤ D)
    (hd' : ∀ w ∈ Icc (fun _ => -1) (fun _ => 1), DifferentiableAt ℝ (R y - R x) w)
    (hb' : ∀ w ∈ Icc (fun _ => -1) (fun _ => 1), ‖fderiv ℝ (R y - R x) w‖ ≤ D * δ) :
    PairExposure (vectorLaw d) (C.level q h A H R x) (C.level q h A H R y)
      h A₀ δ κ D (2*upper) := by
  refine affineExposure k hA fun v => ⟨{
    c := C.coord k x - q.center k
    d := C.coord k y - C.coord k x
    f₀ := H x + A * C.restSlopes q v x k
    g₀ := H y + A * C.restSlopes q v y k
    R z := R x (vec (insertPair k (v,z)))
    S z := R y (vec (insertPair k (v,z)))
    c_bound := C.core_offset q hx k
    d_bound := hk
    level_f := ?_
    level_g := ?_
    regular := replace_diff hD hd hb k v
    mixed := replace_diff (mul_nonneg hD hδ) hd' hb' k v }⟩
  · intro z hz
    rw [level,C.affine_pair q k v x hz]
    ring
  · intro z hz
    rw [level,C.affine_pair q k v y hz]
    ring

end Chart
end BerryTabor.Probe
