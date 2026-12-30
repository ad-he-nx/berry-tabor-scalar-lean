module

public import BerryTabor.ConcentrationTaylorBase

@[expose] public section


/-!
# Taylor coefficients as torus Fourier integrals

The compact angular torus permits termwise differentiation in h.
The coefficient of each power is the Weyl coefficient of the
corresponding real derivative of the angular symbol.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.SmoothLower

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open scoped ContDiff

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d k : ℕ} (A : SmoothLower d k) (H : Batch.FunctionSpace d)

def value (i : ℕ) (h : ℝ) (x : Space d) (q : lattice d) :=
  modes (A.eval H i h) () x q

theorem smooth_value (i : ℕ) (x : Space d) (q : lattice d) :
    ContDiff ℝ ∞ (fun h => A.value H i h x q) :=
  Smooth.coeff_smooth (u := fun h t => (A.eval H i h x t : ℂ))
    (Complex.ofRealCLM.contDiff.comp (A.at_action H i x)) q

theorem eval_deriv (i : ℕ) (h : ℝ) (x : Space d) (t : Angle d) :
    HasDerivAt (fun s => A.eval H i s x t) (A.eval H (i+1) h x t) h := by
  obtain ⟨y,rfl⟩ := project_surjective d t
  have hh : ContDiff ℝ ∞ (fun s => A.eval H i s x (project y)) :=
    (A.at_action H i x).comp (contDiff_id.prodMk contDiff_const)
  simp only [eval,rate,iteratedDeriv_succ]
  exact ((hh.differentiable (by simp)) h).hasDerivAt

theorem value_deriv (hb : A.Bounds H) (i : ℕ) (h : ℝ) (x : Space d) (q : lattice d) :
    HasDerivAt (fun s => A.value H i s x q) (A.value H (i+1) h x q) h := by
  let c := mFourier (-label q)
  let F (i : ℕ) (s : ℝ) (t : Angle d) := c t • (A.eval H i s x t : ℂ)
  have hc (j s) : Continuous (F j s) :=
    c.continuous.smul (Complex.continuous_ofReal.comp (A.angular H j s x))
  obtain ⟨C,hC,hb'⟩ := hb (i+1) 0 (|h|+1)
  have hs : {s : ℝ | |s| < |h|+1} ∈ 𝓝 h :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have hg (t : Angle d) (s : ℝ) (hs : |s| < |h|+1) : ‖F (i+1) s t‖ ≤ C := by
    obtain ⟨y,rfl⟩ := project_surjective d t
    dsimp only [F,c]
    rw [norm_smul,unit_norm,one_mul,Complex.norm_real]
    simpa only [norm_iteratedFDeriv_zero,Function.comp_apply] using hb' s hs.le x y
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F i) (F' := F (i+1))
    (bound := fun _ => C) (μ := volume) hs
    (Eventually.of_forall fun s => (hc i s).aestronglyMeasurable)
    ((hc i h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc (i+1) h).aestronglyMeasurable (Eventually.of_forall hg) (integrable_const _) ?_).2
  exact Eventually.of_forall fun t s _ =>
    ((A.eval_deriv H i s x t).ofReal_comp).const_smul (c t)

theorem iterated_value (hb : A.Bounds H) (i : ℕ) (x : Space d) (q : lattice d) :
    iteratedDeriv i (fun s => A.value H 0 s x q) = fun s => A.value H i s x q := by
  induction i with
  | zero => rw [iteratedDeriv_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun s => (A.value_deriv H hb i s x q).deriv

theorem poly_value (hb : A.Bounds H) (i : ℕ) (x : Space d) (q : lattice d) :
    (A.lower H hb).a (i+1) () x q = (i.factorial : ℝ)⁻¹ • A.value H i 0 x q := by
  change A.polynomial.recipe.val (lift H.val) (i+1) () x q = _
  rw [A.polynomial.recipe_apply]
  simp only [value,modes,coeff,avg,← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [complex,Prescription.eval,polynomial,Nat.add_sub_cancel,
    Complex.ofReal_mul,smul_eq_mul,Complex.real_smul,eval]
  ring

end BerryTabor.Toroidal.Angular.SmoothLower
