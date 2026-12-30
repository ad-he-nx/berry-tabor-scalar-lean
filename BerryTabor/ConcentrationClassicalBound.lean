module

public import BerryTabor.ConcentrationGrowthLaw
public import BerryTabor.GrowingLaw

@[expose] public section


/-!
# Classical angular symbols without differentiability in h

The lower coefficients are fixed smooth prescriptions of the action,
any finite jet of the principal symbol and the angle. At the final
Hamiltonian they must have angular derivatives of at most the growth
of the principal symbol. Only a finite asymptotic expansion is needed.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.Prescription

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (GrowingLower Controlled)
open SmoothLower (Weight Wave)
open scoped ContDiff

variable {d k : ℕ} {H : Batch.FunctionSpace d}

private theorem continuous_of_angle {p : Angle d → ℝ} (hs : ContDiff ℝ ∞ (p ∘ project)) :
    Continuous p :=
  ((project_open d).isQuotientMap (project_continuous d) (project_surjective d)).continuous_iff.mpr
    hs.continuous

theorem weighted_decay {f : Space d → Angle d → ℝ} {C D : ℝ} {N : ℕ}
    (W : Weight H) (hC : 0 ≤ C)
    (hs : ∀ x, ContDiff ℝ ∞ (f x ∘ project))
    (hc : ∀ x y, ‖iteratedFDeriv ℝ N (f x ∘ project) y‖ ≤ C * W.f x)
    (hd : ∀ x y, ‖iteratedFDeriv ℝ 0 (f x ∘ project) y‖ ≤ D * W.f x)
    (j : Unit) (x : Space d) (q : lattice d) :
    ‖modes f j x q‖ * (1+‖q‖)^N ≤ (max D (C * factor d ^ N) * 2^N)* W.f x := by
  have hh : Continuous (complex f x) := Complex.ofRealCLM.continuous.comp
    (continuous_of_angle (hs x))
  have hp := W.positive x
  have hb (y : Point d) :
      ‖iteratedFDeriv ℝ N (complex f x ∘ project) y‖ ≤ C * W.f x := by
    change ‖iteratedFDeriv ℝ N (Complex.ofRealLI ∘ (f x ∘ project)) y‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hs x).contDiffAt (by simp)]
    exact hc x y
  have he (y : Point d) : ‖complex f x (project y)‖ ≤ D * W.f x := by
    rw [complex,Complex.norm_real]
    simpa only [norm_iteratedFDeriv_zero,Function.comp_apply] using hd x y
  refine (avg_decay hh (Complex.ofRealCLM.contDiff.comp (hs x)) (by positivity) hb he q).trans_eq ?_
  rw [mul_right_comm C,← max_mul_of_nonneg _ _ hp.le,mul_right_comm]

variable (A : Prescription d k) (W : Weight H)

/-- The growth constants may depend on the final Hamiltonian. -/
def Growth (A : Prescription d k) (W : Weight H) :=
  ∀ i N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y, ‖iteratedFDeriv ℝ N (A.eval H i x ∘ project) y‖ ≤ C * W.f x

def elliptic (hg : A.Growth W) : GrowingLower H.val where
  a i := A.recipe.val (lift H.val) i
  c := W.c
  pos := W.pos
  growth := W.growth
  nice i m := (A.recipe.rule i).compactify (fun _ => H.smooth.comp (coord d).contDiff)
    (fun _ => (Compactification.χ m).contDiff.comp (coord d).contDiff)
    (fun _ => (Compactification.χ m).hasCompactSupport.comp_homeomorph (coord _).toHomeomorph)
  hermitian i := A.hermitian _ i
  decay i N := by
    obtain ⟨C,hC,hc⟩ := hg i N
    obtain ⟨D,hD,hd⟩ := hg i 0
    rw [A.recipe_apply]
    have hs (x : Space d) : ContDiff ℝ ∞ (A.eval H i x ∘ project) :=
      (A.eval_smooth H i).comp (contDiff_const.prodMk contDiff_id)
    exact ⟨max D (C * factor d ^ N) * 2^N,
      mul_nonneg (hD.trans (le_max_left _ _)) (by positivity),weighted_decay W hC hs hc hd⟩

theorem elliptic_follows (hg : A.Growth W) :
    GrowingLower.follows (H := H) (A.elliptic W hg) A.recipe := fun _ _ => rfl

abbrev AngularFamily (d : ℕ) := ℝ → Space d → Angle d → ℝ

/-- Uniform estimates on the angular remainder, with no h derivatives. -/
structure ErrorBounds (W : Weight H) (r : AngularFamily d) : Prop where
  smooth : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x, ContDiff ℝ ∞ (r h x ∘ project)
  bound : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ x y, ‖iteratedFDeriv ℝ N (r h x ∘ project) y‖ ≤ C * W.f x

namespace ErrorBounds

variable {W : Weight H} {r : AngularFamily d}

theorem decay (hr : ErrorBounds W r) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j x (q : lattice d),
      ‖modes (r h) j x q‖ * (1+‖q‖)^N ≤ B * W.f x := by
  obtain ⟨C,hC,hc⟩ := hr.bound N
  obtain ⟨D,hD,hd⟩ := hr.bound 0
  refine ⟨max D (C * factor d ^ N) * 2^N,
    mul_nonneg (hD.trans (le_max_left _ _)) (by positivity),?_⟩
  filter_upwards [hr.smooth,hc,hd] with h hs hc' hd'
  exact weighted_decay W hC hs hc' hd'

end ErrorBounds
end BerryTabor.Toroidal.Angular.Prescription
