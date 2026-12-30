module

public import BerryTabor.DivisionAverage
public import BerryTabor.DivisionKernel

@[expose] public section


/-!
# Resolving time, the auxiliary gradient and the moving action together

At zero fiber the parametrization lands on the stationary graph over
the prescribed action. The one-order loss for a coefficient is uniform
over all of that graph.
-/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology MeasureTheory Critical Stationary
open scoped ContDiff

abbrev Coordinates (d : ℕ) := ℝ × (Fin d → ℝ) × (Fin d → ℝ)

variable {d n m : ℕ} {S : E d × E d → ℝ} {a : Domain d → ℂ}
    {t : ℝ} {x : E d}

def action (u : Coords d) := (rearrange u).2.2

def FlatCore (S : E d × E d → ℝ) (t : ℝ) (x : E d) (n : ℕ) (a : Domain d → ℂ) : Prop :=
  ∀ u : Coords d, gradient (exponent S t) u = 0 → action u = x → Flat n a (0,u)

def repoint (x : E d) (u : Coords d) (v : Fin d → ℝ) :=
  restore ((rearrange u).1,(rearrange u).2.1,x + WithLp.toLp 2 v)

def change (S : E d × E d → ℝ) (t : ℝ) (x : E d) (w : Coords d × Coordinates d) :
    Domain d := (w.2.1,point S t (repoint x w.1 w.2.2.2) w.2.2.1)

def coordAt (S : E d × E d → ℝ) (t : ℝ) (x : E d) (p : Domain d) : Coordinates d :=
  (p.1, gradient (exponent S t) p.2, (action p.2 - x).ofLp)

theorem change_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) (x : E d) :
    ContDiff ℝ ∞ (change S t x) := by
  have hc : ContDiff ℝ ∞ (fun g : Fin d → ℝ => (WithLp.toLp 2 g : E d)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff
  apply ContDiff.prodMk (contDiff_fst.comp contDiff_snd)
  apply (point_smooth hs t).comp
    (f := fun w : Coords d × Coordinates d => (repoint x w.1 w.2.2.2,w.2.2.1))
  unfold repoint rearrange restore
  fun_prop

theorem coordAt_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) (x : E d) :
    ContDiff ℝ ∞ (coordAt S t x) := by
  have hc : ContDiff ℝ ∞ (fun g : E d => g.ofLp) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff
  have hg := gradient_smooth (exponent_smooth hs t)
  unfold coordAt action rearrange
  fun_prop

theorem change_right (S : E d × E d → ℝ) (t : ℝ) (x : E d) (p : Domain d) :
    change S t x (p.2,coordAt S t x p) = p := by
  have he : repoint x p.2 (action p.2 - x).ofLp = p.2 := by
    rw [repoint,WithLp.toLp_ofLp,add_sub_cancel,action,restore_rearrange]
  simp only [change,coordAt,he,point_same]

theorem coordAt_zero {u : Coords d} (hg : gradient (exponent S t) u = 0)
    (hu : action u = x) : coordAt S t x (0,u) = 0 := by
  simp [coordAt,hg,hu]

theorem change_zero (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0)
    (hf : FlatCore S t x n a) (u : Coords d) :
    Flat n a (change S t x (u,0)) := by
  change Flat n a (0,point S t (repoint x u 0) 0)
  apply hf _ (point_critical hs ht _)
  rw [action,point_row,repoint,rearrange_restore]
  simp

def coefficients (S : E d × E d → ℝ) (t : ℝ) (x : E d) (a : Domain d → ℂ)
    (p : Domain d) : Coordinates d →L[ℝ] ℂ :=
  Hadamard.quotient (a ∘ change S t x) (p.2,coordAt S t x p)

theorem coefficients_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) (x : E d) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (coefficients S t x a) :=
  (Hadamard.quotient_smooth (ha.comp (change_smooth hs t x))).comp
    (contDiff_snd.prodMk (coordAt_smooth hs t x))

theorem coefficients_flat (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) (ha : ContDiff ℝ ∞ a)
    (hf : FlatCore S t x n a) (hm : m < n) {u : Coords d}
    (hg : gradient (exponent S t) u = 0) (hu : action u = x) :
    Flat m (coefficients S t x a) (0,u) := by
  let g (p : Domain d) := (p.2,coordAt S t x p)
  have hc := change_smooth hs t x
  have h₀ : Flat n (a ∘ change S t x) (u,0) :=
    (change_zero hs ht hf u).comp ha hc
  have hq : Flat m (Hadamard.quotient (a ∘ change S t x)) (g (0,u)) := by
    rw [show g (0,u) = (u,0) from Prod.ext rfl (coordAt_zero hg hu)]
    exact Flat.quotient_zero (ha.comp hc) h₀ hm
  exact hq.comp (Hadamard.quotient_smooth (ha.comp hc))
    (show ContDiff ℝ ∞ g from contDiff_snd.prodMk (coordAt_smooth hs t x))

theorem coefficients_eq (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) (ha : ContDiff ℝ ∞ a)
    (hf : FlatCore S t x n a) (hn : 0 < n) (p : Domain d) :
    coefficients S t x a p (coordAt S t x p) = a p := by
  rw [coefficients,Hadamard.quotient_eq (ha.comp (change_smooth hs t x))]
  simp only [Function.comp_apply,change_right,(change_zero hs ht hf p.2).at_zero hn,sub_zero]

end BerryTabor.Canonical.Division
