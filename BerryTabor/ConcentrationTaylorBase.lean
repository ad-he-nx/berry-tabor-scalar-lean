module

public import BerryTabor.ConcentrationHarmonicLaw

@[expose] public section


/-!
# Smooth dependence on the semiclassical parameter

The quantized symbol has the form H plus h times a real smooth function
of h, the action, the Hamiltonian jet and the angle. Only derivatives
in h and the angle require bounds uniform over the action variable.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open scoped ContDiff

variable {d k : ℕ}

structure SmoothLower (d k : ℕ) where
  val : ℝ → Input d k → Angle d → ℝ
  smooth : ContDiff ℝ ∞
    (fun p : ℝ × Input d k × Point d => val p.1 p.2.1 (project p.2.2))

namespace SmoothLower

variable (A : SmoothLower d k) (H : Batch.FunctionSpace d)

/-- Derivatives with respect to the semiclassical parameter. -/
def rate (i : ℕ) (h : ℝ) (x : Input d k) (t : Angle d) :=
  iteratedDeriv i (fun s => A.val s x t) h

def eval (H : Batch.FunctionSpace d) (i : ℕ) (h : ℝ) (x : Space d) (t : Angle d) :=
  A.rate i h (jet k (lift H.val) () x) t

theorem rate_smooth (i : ℕ) : ContDiff ℝ ∞
    (fun p : ℝ × Input d k × Point d => A.rate i p.1 p.2.1 (project p.2.2)) := by
  induction i with
  | zero =>
    simp only [rate,iteratedDeriv_zero]
    exact A.smooth
  | succ i ih =>
    let g (p : ℝ × Input d k × Point d) (s : ℝ) := A.rate i s p.2.1 (project p.2.2)
    have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
      ih.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hh := ContDiff.fderiv (f := g) (g := Prod.fst) hg (n := ∞) contDiff_fst (by simp)
    simp only [rate,iteratedDeriv_succ]
    exact hh.clm_apply (contDiff_const (c := (1:ℝ)))

theorem eval_smooth (i : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Space d × Point d => A.eval H i p.1 p.2.1 (project p.2.2)) := by
  have hh : ContDiff ℝ ∞ (lift H.val ()) := H.smooth.comp (coord d).contDiff
  have hj : ContDiff ℝ ∞ (jet k (lift H.val) ()) :=
    contDiff_id.prodMk (contDiff_pi.mpr fun j => hh.iteratedFDeriv_right (by simp))
  exact (A.rate_smooth i).comp (contDiff_fst.prodMk
    ((hj.comp (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)))

theorem at_action (i : ℕ) (x : Space d) :
    ContDiff ℝ ∞ (fun p : ℝ × Point d => A.eval H i p.1 x (project p.2)) :=
  (A.eval_smooth H i).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

theorem at_time (i : ℕ) (h : ℝ) :
    ContDiff ℝ ∞ (fun p : Space d × Point d => A.eval H i h p.1 (project p.2)) :=
  (A.eval_smooth H i).comp (contDiff_const.prodMk contDiff_id)

/-- Uniformity in action and locally in h. Angular order zero includes
the bound on the function itself. -/
def Bounds (H : Batch.FunctionSpace d) : Prop :=
  ∀ i N : ℕ, ∀ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, |h| ≤ M →
    ∀ x y, ‖iteratedFDeriv ℝ N (A.eval H i h x ∘ project) y‖ ≤ C

def polynomial : Prescription d k where
  lowerOrder i x t := ((i-1).factorial : ℝ)⁻¹ * A.rate (i-1) 0 x t
  smooth i := contDiff_const.mul
    ((A.rate_smooth (i-1)).comp (contDiff_const.prodMk contDiff_id))

theorem polynomial_bounds (hb : A.Bounds H) (i : ℕ) :
    AngleBounds (A.polynomial.eval H i) := by
  intro N
  obtain ⟨C,hC,hc⟩ := hb (i-1) N 0
  let c := ((i-1).factorial : ℝ)⁻¹
  refine ⟨‖c‖*C,mul_nonneg (norm_nonneg _) hC,fun x y => ?_⟩
  have hh : ContDiff ℝ ∞ (A.eval H (i-1) 0 x ∘ project) :=
    (A.at_time H (i-1) 0).comp (contDiff_const.prodMk contDiff_id)
  change ‖iteratedFDeriv ℝ N (c • (A.eval H (i-1) 0 x ∘ project)) y‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hh.of_le (by simp)).contDiffAt,norm_smul]
  exact mul_le_mul_of_nonneg_left (hc 0 (by simp) x y) (norm_nonneg _)

def lower (hb : A.Bounds H) := A.polynomial.bounded H (A.polynomial_bounds H hb)

theorem angular (i : ℕ) (h : ℝ) (x : Space d) :
    Continuous (A.eval H i h x) := by
  have he := (project_open d).isQuotientMap (project_continuous d) (project_surjective d)
  exact he.continuous_iff.mpr ((A.at_time H i h).continuous.comp
    (continuous_const.prodMk continuous_id))

end SmoothLower
end BerryTabor.Toroidal.Angular
