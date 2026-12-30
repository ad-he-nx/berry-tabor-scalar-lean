module

public import BerryTabor.JetFlow
public import BerryTabor.MatchingLocalFourierSupport

@[expose] public section


/-! # Locality of the exact left action at a stationary covector -/
noncomputable section
namespace BerryTabor
open Stationary Set Filter Topology Canonical.Division
open scoped ContDiff RealInnerProductSpace
variable {d n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem Canonical.Division.Flat.cmul {u v : P → ℂ} {p : P}
    (hu : Flat n u p) (hs : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Flat n (fun z => u z * v z) p := by
  intro j hj
  apply norm_le_zero_iff.mp
  refine (norm_iteratedFDeriv_mul_le hs hv p (by simp : (j:ℕ∞ω) ≤ ∞)).trans_eq ?_
  exact Finset.sum_eq_zero fun i hi => by
    rw [hu i (by have := Finset.mem_range.mp hi; omega),norm_zero,mul_zero,zero_mul]

namespace Bilinear
variable [FiniteDimensional ℝ P] {f : P × E d → ℝ} {a : P × E d × E d → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport a) (ha : ContDiff ℝ ∞ a)
    (τ : P →L[ℝ] ℝ)
theorem flat_symbol {p : P} (hp : τ p = 0)
    (h : Flat (2*n) a (p,0,mean f (p,0))) : Flat n (symbol hf hc ha τ) p := by
  refine (family hf hc ha).flat_value _ _ hp ?_
  let T (u : P × E (d+d)) := (u.1,transform f u.1 u.2)
  have he : T (p,0) = (p,0,mean f (p,0)) := by simp [T,transform,rotate,shear]
  rw [← he] at h
  exact h.comp ha (show ContDiff ℝ ∞ T from contDiff_fst.prodMk (smooth hf))

end Bilinear

namespace Canonical
variable {S : E d × E d → ℝ} {a : Input d → ℂ} {b : Left.Data d → ℂ}

theorem flat_product (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (t : ℝ) (x : E d) (y : E d × E d)
    (h : Flat n b (0,x,momentum t (x,y))) :
    Flat n (Left.product a b)
      ((0,x,y),0,Bilinear.mean (Left.displaced (phase S t)) ((0,x,y),0)) := by
  have he : Bilinear.mean (Left.displaced (phase S t)) ((0,x,y),0) = momentum t (x,y) := by
    let g := Bilinear.mean (Left.displaced (phase S t)) ((0,x,y),0) - momentum t (x,y)
    have hh : ⟪g,g⟫ = 0 := by
      unfold g
      rw [inner_sub_left,Left.momentum (smooth_phase hs t),
        Toroidal.FourierLocal.phase_momentum hs,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)
  rw [he]
  let T (u : Input d × E d × E d) := (u.1.1,u.1.2.1,u.2.2)
  let A (u : Input d × E d × E d) := a (u.1.1,u.1.2.1+u.2.1,u.1.2.2)
  have ht : ContDiff ℝ ∞ T := by unfold T; fun_prop
  have hu : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have h' : Flat n b (T ((0,x,y),0,momentum t (x,y))) := h
  exact (h'.comp hb ht).cmul (hb.comp ht) hu

end Canonical
end BerryTabor
