module

public import BerryTabor.ConcentrationHarmonicLocal
public import BerryTabor.ConcentrationHarmonicLower

@[expose] public section


/-!
# Germ-local angular symbols driven by smooth parameters

The parameter may depend on the local Hamiltonian. For arbitrary
smooth input families the chain rule gives a common local bound on
all weighted Fourier derivatives.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ} {X E Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Z]
    {u : X → Angle d → ℂ} {g : Z → E → X}

private theorem jets (hs : Cube.Family g) (n : ℕ) (p : Z × E) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ q in 𝓝 p, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (g q.1) q.2‖ ≤ B := by
  obtain ⟨B,hB⟩ := Finite.exists_le fun i : Fin (n+1) =>
    ‖iteratedFDeriv ℝ i.val (g p.1) p.2‖
  refine ⟨max 1 (B+1),le_max_left _ _,?_⟩
  have he : ∀ᶠ q in 𝓝 p, ∀ i : Fin (n+1), ‖iteratedFDeriv ℝ i.val (g q.1) q.2‖ < B+1 := by
    rw [eventually_all]
    exact fun i => (hs.joint i.val).norm.continuousAt.eventually
      (gt_mem_nhds ((hB i).trans_lt (lt_add_one _)))
  filter_upwards [he] with q hq
  exact fun i hi => (hq ⟨i,by omega⟩).le.trans (le_max_right _ _)

variable [FiniteDimensional ℝ X]

theorem Smooth.comp_bound (hu : Smooth u) (hs : Cube.Family g)
    (n N : ℕ) (p : Z × E) :
    ∃ B : lattice d → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧
      ∀ᶠ q in 𝓝 p, ∀ k, ‖iteratedFDeriv ℝ n (coeff u k ∘ g q.1) q.2‖ * (1+‖k‖)^N ≤ B k := by
  obtain ⟨A,hA,hA',ha⟩ := hu.dominated (g p.1 p.2) n N
  obtain ⟨D,hD,hd⟩ := jets hs n p
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  refine ⟨fun k => (n.factorial:ℝ) * A k * D^n,(hA.mul_left _).mul_right _,
    fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA' k)) (pow_nonneg hD₀ _),?_⟩
  filter_upwards [hd,hs.continuous.continuousAt.eventually ha] with q hq hq'
  intro k
  have hi (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (coeff u k) (g q.1 q.2)‖ ≤ A k / (1+‖k‖)^N :=
    (le_div_iff₀ (by positivity)).mpr (hq' k i hi)
  have he := norm_iteratedFDeriv_comp_le (hu.coeff_smooth k) (hs.smooth q.1)
    (by simp : (n:ℕ∞ω) ≤ ∞) q.2 hi
    (D := D) (fun i hi hi' => (hq i hi').trans (le_self_pow₀ hD (by omega)))
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_
  field_simp

variable {J : Type} {v : Background J (Space d) → J → Space d → X}

def param (u : X → Angle d → ℂ) (v : Background J (Space d) → J → Space d → X)
    (H : Background J (Space d)) : Modes J (Space d) (lattice d) :=
  fun j x k => coeff u k (v H j x)

theorem Smooth.modeRule (hu : Smooth u) (hv : Local v) :
    RapidModes.ModeRule (param u v) := by
  refine ⟨fun k => hv.comp (hu.coeff_smooth k),?_⟩
  intro Z' Y _ _ _ H hh
  refine ⟨fun j k => (hv.comp (hu.coeff_smooth k)).family hh j,?_⟩
  exact fun j n N p => hu.comp_bound (hv.family hh j) n N p

def realParam (r : X → Angle d → ℝ) (v : Background J (Space d) → J → Space d → X) :=
  param (fun x t => (r x t : ℂ)) v

theorem realParam_rule {r : X → Angle d → ℝ}
    (hr : ContDiff ℝ ∞ (fun p : X × Point d => r p.1 (project p.2))) (hv : Local v) :
    RapidModes.ModeRule (realParam r v) :=
  Smooth.modeRule (u := fun x t => (r x t : ℂ)) (Complex.ofRealCLM.contDiff.comp hr) hv

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] [NormedAddCommGroup X] in
theorem realParam_hermitian (r : X → Angle d → ℝ)
    (v : Background J (Space d) → J → Space d → X) (H : Background J (Space d)) :
    Toroidal.adj (realParam r v H) = realParam r v H := by
  funext j x k
  exact congrFun (congrFun (congrFun (hermitian (fun y => r (v H j y))) ()) x) k

end BerryTabor.Toroidal.Angular
