module

public import BerryTabor.ConcentrationTaylorCompact
public import BerryTabor.GrowingRecipe

@[expose] public section


/-!
# Smooth angular coefficients with elliptic growth

Normalize only for the estimates. The finite-jet prescription used for
prevalence is the original one, fixed independently of H. The weight
and all of its growth constants can be chosen after H is known.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.SmoothLower

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (GrowingLower)
open scoped ContDiff

variable {d k : ℕ}

structure Weight (H : Batch.FunctionSpace d) where
  c : ℝ
  pos : ∀ x, 1 ≤ H.val x + c
  growth : ∃ K : ℕ, ∃ D : ℝ, 0 ≤ D ∧
    ∀ x y, H.val (x+y)+c ≤ D*(1+‖y‖)^K*(H.val x+c)

variable {H : Batch.FunctionSpace d} (W : Weight H) (A : SmoothLower d k)

/-- Mixed h and angular derivatives have at most the growth of H. -/
def RelativeBounds (A : SmoothLower d k) (W : Weight H) :=
  ∀ i N : ℕ, ∀ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, |h| ≤ M →
    ∀ x y, ‖iteratedFDeriv ℝ N (A.eval H i h x ∘ project) y‖ ≤ C * (H.val (coord d x)+W.c)

namespace Weight

def f (x : Space d) := H.val (coord d x) + W.c

theorem positive (x : Space d) : 0 < W.f x := zero_lt_one.trans_le (W.pos _)

def normalized : SmoothLower d k where
  val h z t := (W.f z.1)⁻¹ * A.val h z t
  smooth := by
    have hh : ContDiff ℝ ∞ W.f := (H.smooth.comp (coord d).contDiff).add contDiff_const
    exact (((hh.inv (fun x => (W.positive x).ne')).comp
      (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)))).mul A.smooth

theorem normalized_eval (i : ℕ) (h : ℝ) (x : Space d) :
    (W.normalized A).eval H i h x = (W.f x)⁻¹ • A.eval H i h x := by
  funext t
  change iteratedDeriv i (fun s => (W.f x)⁻¹ * A.val s (jet k (lift H.val) () x) t) h = _
  rw [iteratedDeriv_const_mul_field]
  rfl

theorem bounds (hb : A.RelativeBounds W) : (W.normalized A).Bounds H := by
  intro i N M
  obtain ⟨C,hC,hc⟩ := hb i N M
  refine ⟨C,hC,fun h hh x y => ?_⟩
  have hs : ContDiff ℝ ∞ (A.eval H i h x ∘ project) :=
    (A.at_time H i h).comp (contDiff_const.prodMk contDiff_id)
  rw [W.normalized_eval]
  change ‖iteratedFDeriv ℝ N ((W.f x)⁻¹ • (A.eval H i h x ∘ project)) y‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hs.of_le (by simp)).contDiffAt,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (W.positive x)),inv_mul_le_iff₀ (W.positive x),
    mul_comm (W.f x)]
  exact hc h hh x y

theorem normalized_value (i : ℕ) (h : ℝ) (x : Space d) (q : lattice d) :
    (W.normalized A).value H i h x q = (W.f x)⁻¹ • A.value H i h x q := by
  simp only [value,modes,coeff,avg,← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [complex,W.normalized_eval,Pi.smul_apply,Complex.ofReal_mul,
    smul_eq_mul,Complex.real_smul]
  ring

theorem normalized_poly (hb : A.RelativeBounds W) (i : ℕ) (x : Space d) (q : lattice d) :
    ((W.normalized A).lower H (W.bounds A hb)).a i () x q =
      (W.f x)⁻¹ • A.polynomial.recipe.val (lift H.val) i () x q := by
  change (W.normalized A).polynomial.recipe.val (lift H.val) i () x q = _
  rw [(W.normalized A).polynomial.recipe_apply,A.polynomial.recipe_apply]
  simp only [modes,coeff,avg,← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [complex,Prescription.eval,polynomial,normalized,rate,jet,
    iteratedDeriv_const_mul_field,Complex.ofReal_mul,smul_eq_mul,Complex.real_smul]
  ring

def growing (hb : A.RelativeBounds W) : GrowingLower H.val where
  a i := A.polynomial.recipe.val (lift H.val) i
  c := W.c
  pos := W.pos
  growth := W.growth
  nice i m := (A.polynomial.recipe.rule i).compactify (fun _ => H.smooth.comp (coord d).contDiff)
    (fun _ => (Compactification.χ m).contDiff.comp (coord d).contDiff)
    (fun _ => (Compactification.χ m).hasCompactSupport.comp_homeomorph (coord _).toHomeomorph)
  hermitian i := A.polynomial.hermitian _ i
  decay i N := by
    obtain ⟨C,hC,hc⟩ := ((W.normalized A).lower H (W.bounds A hb)).decay i N
    refine ⟨C,hC,fun j x q => ?_⟩
    have hh := hc () x q
    rw [W.normalized_poly A hb,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr
      (W.positive x)),mul_assoc,inv_mul_le_iff₀ (W.positive x),mul_comm (W.f x)] at hh
    exact hh

theorem follows (hb : A.RelativeBounds W) :
    GrowingLower.follows (H := H) (W.growing A hb) A.polynomial.recipe := fun _ _ => rfl

end Weight
end BerryTabor.Toroidal.Angular.SmoothLower
