module

public import BerryTabor.RapidParamBounds
public import BerryTabor.RapidJointProduct

@[expose] public section


/-! # The angular homological solve preserves joint rapid decay -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Filter Set Topology Symbol
open scoped ContDiff

variable {E J Y Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z]
    {L : Submodule ℤ E} {a b : Z → Y → Modes J E L}


theorem Joint.inverse (ha : Joint a) {w : Z → Y → J → E → E}
    (hw : ∀ j, Cube.Family (fun z (r : Y × E) => w z r.1 j r.2)) (δ : ℝ) (τ : ℕ)
    (hs : ∀ j k, Cube.Family (component
      (fun z y => Symbol.multiplier (w z y) δ τ (a z y)) j k)) :
    Joint (fun z y => Symbol.multiplier (w z y) δ τ (a z y)) where
  family := hs
  bound j n N p := by
    let loss (i : ℕ) := τ + (τ+1)*i
    choose C hC hc using fun i => param_bound (L := L) (hw j) δ τ i p
    choose D hD hd hd' using fun i => ha.bound j (n-i) (loss i+N) p
    let R := Finset.range (n+1)
    refine ⟨fun k => ∑ i ∈ R, (n.choose i : ℝ) * C i * D i k,
      summable_sum fun i _ => (hD i).mul_left _,fun k =>
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (hd i k),?_⟩
    have hu := (eventually_all_finset (I := R)).2 fun i _ => (hc i).and (hd' i)
    filter_upwards [hu] with q hq
    intro k
    let g (z : Z) (r : Y × E) := w z r.1 j r.2
    let F := param g δ τ k q.1

    have he : component (fun z y => Symbol.multiplier (w z y) δ τ (a z y)) j k q.1 =
        F • component a j k q.1 := by
      funext y
      exact Homological.solve _ _ _ _ _
    have hf : ContDiff ℝ ∞ F :=
      contDiff_const.mul (Homological.reciprocal_smooth.comp (contDiff_const.mul
        ((innerSL ℝ (k:E)).contDiff.comp ((hw j).smooth q.1))))
    rw [he]
    have hm := norm_iteratedFDeriv_smul_le hf ((ha.family j k).smooth q.1)
      q.2 (by simp : (n : ℕ∞ω) ≤ ∞)
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (1+‖k‖)^N)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := (hq i hi).2 k
    rw [pow_add] at h
    calc
      _ ≤ (n.choose i : ℝ) * (C i * (1+‖k‖)^(loss i)) *
          ‖iteratedFDeriv ℝ (n-i) (component a j k q.1) q.2‖ * (1+‖k‖)^N := by
        gcongr
        exact (hq i hi).1 k
      _ = (n.choose i : ℝ) * C i * (‖iteratedFDeriv ℝ (n-i) (component a j k q.1) q.2‖ *
          ((1+‖k‖)^(loss i) * (1+‖k‖)^N)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg _) (hC i))

end BerryTabor.Toroidal.RapidModes
