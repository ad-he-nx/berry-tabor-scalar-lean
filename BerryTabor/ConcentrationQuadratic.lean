module

public import BerryTabor.ConcentrationJets

@[expose] public section


/-!
# Almost sure nondegeneracy of an independent initial block

For a fixed point and arbitrary smooth background, a translation in one
linear coefficient tests a partial derivative. A simultaneous translation
in the diagonal quadratic coefficients tests the Hessian determinant.
Each line has only finitely many bad parameters.
-/

open Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Probe.Jets

variable {d : ℕ}

def quad (w : Parameters d) (x : Action d) :=
  (w (.inl none) + ∑ i, w (.inl (some i)) * x i) +
    ∑ p : Fin d × Fin d, w (.inr p) * (x p.1 * x p.2)

lemma quad_smooth (w : Parameters d) : ContDiff ℝ ∞ (quad w) := by
  unfold quad
  fun_prop

lemma quad_add (w v : Parameters d) (t : ℝ) (x : Action d) :
    quad (w + t • v) x = quad w x + t * quad v x := by
  simp only [quad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

def linearDir (i : Fin d) : Parameters d := Pi.single (.inl (some i)) 1

lemma quad_linearDir (i : Fin d) (x : Action d) : quad (linearDir i) x = x i := by
  simp [quad,linearDir,Pi.single_apply,ite_mul]

def radialDir (d : ℕ) : Parameters d
  | .inl _ => 0
  | .inr (i,j) => if i = j then 1/2 else 0

lemma quad_radialDir (x : Action d) : quad (radialDir d) x = radial x := by
  simp [quad,radialDir,radial,Fintype.sum_prod_type,ite_mul,Finset.mul_sum,sq]

variable {f : Action d → ℝ} {a : ℝ}

def shifted (f : Action d → ℝ) (a : ℝ) (w : Parameters d) (x : Action d) :=
  f x + a * quad w x

lemma shifted_smooth (hf : ContDiff ℝ ∞ f) (w : Parameters d) :
    ContDiff ℝ ∞ (shifted f a w) :=
  hf.add (contDiff_const.mul (quad_smooth _))

lemma shifted_joint (hf : ContDiff ℝ ∞ f) :
    Measurable (fun z : Parameters d × Action d => shifted f a z.1 z.2) := by
  have hc := hf.continuous
  apply Continuous.measurable
  unfold shifted quad
  fun_prop

lemma shifted_direction (ha : a ≠ 0) (w b : Parameters d) (t : ℝ) :
    shifted f a (w + t • (a⁻¹ • b)) =
      fun x => shifted f a w x + t * quad b x := by
  funext x
  have he : w + t • (a⁻¹ • b) = w + (t*a⁻¹) • b := by rw [smul_smul]
  rw [he,shifted,quad_add,shifted]
  field_simp
  ring

lemma shifted_part (hf : ContDiff ℝ ∞ f) (ha : a ≠ 0) (x : Action d) (i : Fin d) :
    ∀ᵐ v ∂vectorLaw d, part i (shifted f a (vec v)) x ≠ 0 := by
  refine ae_of_finite_lines (P := fun w => part i (shifted f a w) x ≠ 0)
    ?_ (a⁻¹ • linearDir i) (fun w => ?_)
  · have hm := measurable_part (f := shifted f a) i (shifted_smooth hf) (shifted_joint hf)
    exact (measurableSet_eq_fun
      (hm.comp (measurable_id.prodMk (measurable_const (a := x)))) measurable_const).compl
  · refine (Set.finite_singleton (-part i (shifted f a w) x)).subset ?_
    intro t ht
    have hz : part i (shifted f a (w + t • a⁻¹ • linearDir i)) x = 0 := not_ne_iff.mp ht
    rw [shifted_direction ha] at hz
    simp only [quad_linearDir,part_add i (shifted_smooth hf w) (contDiff_const.mul
      (contDiff_apply ℝ (fun _ => ℝ) i)),part_mul i t (contDiff_apply ℝ (fun _ => ℝ) i),part_proj,
      ite_true,mul_one] at hz
    exact show t = _ by linarith

lemma shifted_det (hf : ContDiff ℝ ∞ f) (ha : a ≠ 0) (x : Action d) :
    ∀ᵐ v ∂vectorLaw d, (hessian (shifted f a (vec v)) x).det ≠ 0 := by
  refine ae_of_finite_lines (P := fun w => (hessian (shifted f a w) x).det ≠ 0)
    ?_ (a⁻¹ • radialDir d) (fun w => ?_)
  · have hm := measurable_det (f := shifted f a) (shifted_smooth hf) (shifted_joint hf)
    exact (measurableSet_eq_fun
      (hm.comp (measurable_id.prodMk (measurable_const (a := x)))) measurable_const).compl
  · refine (finite_singular_shifts (hessian (shifted f a w) x)).subset ?_
    intro t ht
    have hz : (hessian (shifted f a (w + t • a⁻¹ • radialDir d)) x).det = 0 := not_ne_iff.mp ht
    rw [shifted_direction ha] at hz
    simp only [quad_radialDir,hessian_shift (shifted_smooth hf w) t x] at hz
    exact hz

theorem shifted_regular (hf : ContDiff ℝ ∞ f) (ha : a ≠ 0) (x : Action d) :
    ∀ᵐ v ∂vectorLaw d, Regular (shifted f a (vec v)) x :=
  ((ae_all_iff.mpr (shifted_part hf ha x))).and (shifted_det hf ha x)

end BerryTabor.Probe.Jets
