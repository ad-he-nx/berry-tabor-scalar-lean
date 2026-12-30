module

public import BerryTabor.FiberPull

@[expose] public section


/-! # Exact parameterized change of variables, including support -/
noncomputable section
namespace BerryTabor.Fiber
open Set Filter Topology MeasureTheory Stationary
open scoped ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P × E m → E m}

namespace Chart
variable (c : Chart g) {a : P × E m → ℂ}

theorem change (hs : tsupport a ⊆ c.domain) (p : P) (G : E m → ℂ) :
    (∫ x, a (p,x) * G (g (p,x))) = ∫ y, c.pull a (p,y) * G y := by
  let f (x : E m) := a (p,x) * G (g (p,x))
  have he : Function.support f ⊆ c.back p '' c.sectionAt p := by
    intro x hx
    have hh : a (p,x) ≠ 0 := left_ne_zero_of_mul hx
    obtain ⟨y,hy,hy'⟩ := hs (subset_closure hh)
    have h₁ : p = y.1 := by rw [← c.first hy,hy']
    refine ⟨y.2,?_,?_⟩
    · change (p,y.2) ∈ c.D
      rwa [h₁,Prod.mk.eta]
    · change (c.e.symm (p,y.2)).2 = x
      rw [h₁,Prod.mk.eta,hy']
  have hd : ∀ x ∈ c.sectionAt p, HasFDerivWithinAt (c.back p)
      (fderiv ℝ (c.back p) x) (c.sectionAt p) x :=
    fun x hx => ((c.back_smooth hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt

  change (∫ x, f x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.back p '' c.sectionAt p)
    (fun x hx => by_contra fun h' => hx (he h')),
    integral_image_eq_integral_abs_det_fderiv_smul volume (c.open_section p).measurableSet
      hd (c.inj p) f,← integral_indicator (c.open_section p).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ c.sectionAt p
  · have hh : (p,x) ∈ c.D := hx
    simp only [pull,indicator_of_mem hx,indicator_of_mem hh,density,f,c.right hx,
      c.back_eq hx,c.transverse_eq hh,smul_mul_assoc]
  · have hh : (p,x) ∉ c.D := hx
    simp only [pull,indicator_of_notMem hx,indicator_of_notMem hh,zero_mul]

end Chart
end BerryTabor.Fiber
