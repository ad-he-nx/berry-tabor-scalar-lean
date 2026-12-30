module

public import BerryTabor.ConcentrationAC
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section


/-!
# Measurable action jets and scalar shifts

We use ordinary partial derivatives in action coordinates. Joint
measurability in an arbitrary parameter follows by taking limits of
measurable difference quotients. The Hessian shifts by a scalar matrix
upon addition of half the sum of the squares of the coordinates.
-/

open Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Probe.Jets

abbrev Action (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def part (i : Fin d) (f : Action d → ℝ) (x : Action d) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def hessian (f : Action d → ℝ) (x : Action d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => part i (part j f) x

def Regular (f : Action d → ℝ) (x : Action d) : Prop :=
  (∀ i, part i f x ≠ 0) ∧ (hessian f x).det ≠ 0

lemma smooth_part (i : Fin d) {f : Action d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (part i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma part_eq (i : Fin d) {f g : Action d → ℝ} {x : Action d} (he : f =ᶠ[𝓝 x] g) :
    part i f =ᶠ[𝓝 x] part i g := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  rw [part,part,hy.fderiv_eq]

lemma regular_iff {f g : Action d → ℝ} {x : Action d} (he : f =ᶠ[𝓝 x] g) :
    Regular f x ↔ Regular g x := by
  have hh : hessian f x = hessian g x := by
    ext i j
    exact (part_eq i (part_eq j he)).eq_of_nhds
  simp only [Regular,hh,fun i => (part_eq i he).eq_of_nhds]

section Param
variable {α : Type*} [MeasurableSpace α] {f : α → Action d → ℝ}

lemma measurable_part (i : Fin d) (hs : ∀ a, ContDiff ℝ ∞ (f a))
    (hm : Measurable (fun z : α × Action d => f z.1 z.2)) :
    Measurable (fun z : α × Action d => part i (f z.1) z.2) := by
  let v : Action d := Pi.single i 1
  let g (t : ℝ) (z : α × Action d) := t⁻¹ • (f z.1 (z.2 + t • v) - f z.1 z.2)
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ)) (f := g)
  · intro t
    have hh : Measurable (fun z : α × Action d => (z.1,z.2 + t • v)) := by fun_prop
    exact (measurable_const (a := t⁻¹)).smul ((hm.comp hh).sub hm)
  · refine tendsto_pi_nhds.mpr fun z => ?_
    exact (((hs z.1).differentiable (by simp) z.2).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero

lemma measurable_det (hs : ∀ a, ContDiff ℝ ∞ (f a))
    (hm : Measurable (fun z : α × Action d => f z.1 z.2)) :
    Measurable (fun z : α × Action d => (hessian (f z.1) z.2).det) := by
  have hh : Measurable (fun z : α × Action d => fun i j => part i (part j (f z.1)) z.2) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      measurable_part (f := fun a => part j (f a)) i (fun a => smooth_part j (hs a))
        (measurable_part (f := f) j hs hm)
  have hc : Continuous (fun x : Fin d → Fin d → ℝ => (Matrix.of x).det) :=
    Continuous.matrix_det (A := fun x => Matrix.of x) continuous_id
  exact hc.measurable.comp hh

lemma measurable_regular (hs : ∀ a, ContDiff ℝ ∞ (f a))
    (hm : Measurable (fun z : α × Action d => f z.1 z.2)) :
    MeasurableSet {z : α × Action d | Regular (f z.1) z.2} := by
  change MeasurableSet ({z : α × Action d | ∀ i, part i (f z.1) z.2 ≠ 0} ∩
    {z | (hessian (f z.1) z.2).det ≠ 0})
  refine MeasurableSet.inter ?_ (measurableSet_eq_fun (measurable_det hs hm) measurable_const).compl
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_eq_fun (measurable_part i hs hm) measurable_const).compl

end Param

lemma part_add (i : Fin d) {f g : Action d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    part i (fun x => f x + g x) = fun x => part i f x + part i g x := by
  ext x
  rw [part, fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma part_mul (i : Fin d) (c : ℝ) {f : Action d → ℝ} (hf : ContDiff ℝ ∞ f) :
    part i (fun x => c * f x) = fun x => c * part i f x := by
  ext x
  change fderiv ℝ (fun x => c • f x) x (Pi.single i 1) = _
  rw [fderiv_fun_const_smul (hf.differentiable (by simp) x)]
  rfl

lemma part_proj (i j : Fin d) (x : Action d) :
    part i (fun y => y j) x = if i = j then 1 else 0 := by
  change fderiv ℝ (ContinuousLinearMap.proj j : Action d →L[ℝ] ℝ) x (Pi.single i 1) = _
  rw [ContinuousLinearMap.fderiv]
  simp [Pi.single_apply,eq_comm]

def radial (x : Action d) := (1/2 : ℝ) * ∑ i, (x i)^2

lemma radial_smooth : ContDiff ℝ ∞ (radial (d := d)) := by
  unfold radial
  fun_prop

lemma part_radial (i : Fin d) : part i radial = fun x => x i := by
  have h (j : Fin d) : ContDiff ℝ ∞ (fun x : Action d => (x j)^2) := by fun_prop
  have hs : ContDiff ℝ ∞ (fun x : Action d => ∑ j, (x j)^2) := by fun_prop
  unfold radial
  rw [part_mul i _ hs]
  funext x
  rw [part, fderiv_fun_sum (A := fun (j : Fin d) (x : Action d) => (x j)^2) (u := Finset.univ)
    (fun j _ => (h j).differentiable (by simp) x), sum_apply]
  have he (j : Fin d) : fderiv ℝ (fun x : Action d => (x j)^2) x (Pi.single i 1) =
      (2 * x j) * (if i = j then 1 else 0) := by
    rw [fderiv_fun_pow _ ((contDiff_apply ℝ (fun _ => ℝ) j (n := ∞)).differentiable (by simp) x),
      smul_apply,smul_eq_mul]
    change _ * part i (fun x => x j) x = _
    rw [part_proj]
    norm_num
  simp only [he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

lemma hessian_shift {f : Action d → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Action d) :
    hessian (fun y => f y + t * radial y) x = hessian f x + Matrix.scalar _ t := by
  ext i j
  simp only [hessian, Matrix.of_apply,Matrix.add_apply,Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [part_add _ hf (contDiff_const.mul radial_smooth),
    part_mul _ _ radial_smooth,part_radial,
    part_add _ (smooth_part _ hf) (contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) j)),
    part_mul _ _ (contDiff_apply ℝ (fun _ => ℝ) j)]
  simp [part_proj,mul_ite]

end BerryTabor.Probe.Jets
