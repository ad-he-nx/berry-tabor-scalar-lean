module

public import BerryTabor.JetBase

@[expose] public section


/-!
# Smooth rules on a finite action jet

The space of jets records the entire Fréchet derivative at every order
through k, including the value at order zero. The smooth scalar readout
may also use the semiclassical parameter and the base action. The family
condition follows from the chain rule with all mixed derivatives.
-/

noncomputable section

namespace BerryTabor

open Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point)

namespace Cube.Family

variable {Z E F G : Type} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Z → E × F → G} {b : Z → E → F}

/-- Spatial derivatives in the second argument. The first argument is held
fixed during differentiation and is itself a smooth variable in the result. -/
theorem partialJet (hf : Family f) (hb : Family b) (k : ℕ) :
    Family (fun z y => iteratedFDeriv ℝ k (fun x => f z (y,x)) (b z y)) := by
  let L := ContinuousLinearMap.inr ℝ E F
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := G) (fun _ : Fin k => L)
  have he (z : Z) (y : E) (x : F) :
      iteratedFDeriv ℝ k (fun w => f z (y,w)) x = A (iteratedFDeriv ℝ k (f z) (y,x)) := by
    let u := fun p : E × F => f z ((y,0) + p)
    have hu : ContDiff ℝ ∞ u := (hf.smooth z).comp (contDiff_const.add contDiff_id)
    have hcomp : u ∘ L = (fun w => f z (y,w)) := by
      funext w
      simp [L,u]
    rw [← hcomp,L.iteratedFDeriv_comp_right hu x (by simp)]
    unfold u
    rw [iteratedFDeriv_comp_add_left]
    have hL : (y,0) + L x = (y,x) := by simp [L]
    rw [hL]
    rfl
  simp_rw [he]
  exact (constant A.contDiff).comp
    ((hf.jet k).comp ((constant contDiff_id).prodMk hb))

end Cube.Family

namespace Jet

open Cube (Family)

abbrev Data (d k : ℕ) := ∀ j : Fin (k+1), Point d [×j.val]→L[ℝ] ℝ
abbrev Input (d k : ℕ) := ℝ × Point d × Data d k

variable {d k : ℕ}

def jetData (k : ℕ) (f : Point d → ℝ) (x : Point d) : Data d k :=
  fun j => iteratedFDeriv ℝ j.val f x

theorem jetData_germ {f g : Point d → ℝ} {x : Point d} (he : f =ᶠ[𝓝 x] g) (k : ℕ) :
    jetData k f x = jetData k g x := by
  funext j
  exact (he.iteratedFDeriv ℝ j.val).eq_of_nhds

theorem jetData_family {Z E : Type} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z → E × Point d → ℝ} {b : Z → E → Point d}
    (hf : Family f) (hb : Family b) (k : ℕ) :
    Family (fun z y => jetData k (fun x => f z (y,x)) (b z y)) :=
  Family.pi fun j => hf.partialJet hb j.val

/-- The subprincipal rule may be any smooth function of the time,
the action, and finitely many spatial derivatives. -/
def Rule.ofJet (k : ℕ) (u : Input d k → ℝ) (hu : ContDiff ℝ ∞ u) : Rule d where
  R f h x := u (h,x,jetData k f x)
  germ he _ := by rw [jetData_germ he]
  family hf ha hb :=
    (Family.constant hu).comp (ha.prodMk (hb.prodMk (jetData_family hf hb k)))

@[simp] theorem Rule.ofJet_apply (u : Input d k → ℝ) (hu : ContDiff ℝ ∞ u)
    (f : Point d → ℝ) (h : ℝ) (x : Point d) :
    (Rule.ofJet k u hu).symbol f h x = f x + h * u (h,x,jetData k f x) := rfl

/-- Closure under a finite expansion with different rules at distinct
orders. The first coefficient in this sum has order h in the symbol. -/
def Rule.expansion {m : ℕ} (u : Fin m → Rule d) : Rule d where
  R f h x := ∑ i : Fin m, h^i.val * (u i).R f h x
  germ he h := Finset.sum_congr rfl fun i _ => congrArg (h^i.val * ·) ((u i).germ he h)
  family := by
    intro Z E _ _ _ f a b hf ha hb
    refine Family.sum Finset.univ (u := fun i : Fin m => fun z y =>
      (a z y)^i.val * (u i).R (fun x => f z (y,x)) (a z y) (b z y)) ?_
    intro i _
    exact ((Family.constant (u := fun t : ℝ => t^i.val) (by fun_prop)).comp ha).mul
      ((u i).family hf ha hb)

theorem Rule.expansion_apply {m : ℕ} (u : Fin m → Rule d)
    (f : Point d → ℝ) (h : ℝ) (x : Point d) :
    (Rule.expansion u).symbol f h x = f x + ∑ i : Fin m, h^(i.val+1) * (u i).R f h x := by
  simp only [Rule.symbol,Rule.expansion,Finset.mul_sum,pow_succ',mul_assoc]

end Jet
end BerryTabor

