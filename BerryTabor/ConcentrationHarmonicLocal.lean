module

public import BerryTabor.ConcentrationHarmonicIntegral
public import BerryTabor.RapidModeRule

@[expose] public section


/-!
# Local Fourier bounds for variable amplitudes

The input parameter can later be a finite jet of the Hamiltonian.
Localize the parameter to a compact neighborhood before estimating
its derivatives. The amplitude itself needs no support hypothesis.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → Angle d → ℂ}

theorem Regular.dominated (hf : Regular u) (n N : ℕ) :
    ∃ B : lattice d → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧ ∀ x k, ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (coeff u k) x‖ * (1+‖k‖)^N ≤ B k := by
  let p := Module.finrank ℤ (lattice d) + 1
  choose D hD hd using fun i => hf.decay i (N+p)
  obtain ⟨C,hC⟩ := Finite.exists_le fun i : Fin (n+1) => D i.val
  have hc : 0 ≤ C := (hD 0).trans (hC ⟨0,by omega⟩)
  refine ⟨fun k => C * ((1+‖k‖)^p)⁻¹,
    (RapidModes.summable_weight (lattice d) (Nat.lt_succ_self _)).mul_left _,
    fun k => by positivity,fun x k i hi => ?_⟩
  dsimp only
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact (hd i x k).trans (hC ⟨i,by omega⟩)

/-- Ordinary joint smoothness on the covering space of the torus. -/
def Smooth (u : X → Angle d → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun p : X × Point d => u p.1 (project p.2))

namespace Smooth

variable [FiniteDimensional ℝ X]

theorem localize (hu : Smooth u) (x : X) :
    ∃ v : X → Angle d → ℂ, Regular v ∧ u =ᶠ[𝓝 x] v := by
  let β : ContDiffBump x := ⟨1,2,by norm_num,by norm_num⟩
  let v (y : X) (t : Angle d) := β y • u y t
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · exact (β.contDiff.comp contDiff_fst).smul hu
  · refine ⟨tsupport β,β.hasCompactSupport,fun y hy t => ?_⟩
    dsimp only [v]
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
  filter_upwards [β.eventuallyEq_one] with y hy
  exact funext fun t => by simp only [v,hy,Pi.one_apply,one_smul]

theorem coeff_smooth (hu : Smooth u) (k : lattice d) : ContDiff ℝ ∞ (coeff u k) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨v,hv,he⟩ := hu.localize x
  exact (hv.coeff_smooth k).contDiffAt.congr_of_eventuallyEq
    (he.fun_comp (fun f => avg f k))

theorem dominated (hu : Smooth u) (x : X) (n N : ℕ) :
    ∃ B : lattice d → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧ ∀ᶠ y in 𝓝 x, ∀ k, ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (coeff u k) y‖ * (1+‖k‖)^N ≤ B k := by
  obtain ⟨v,hv,he⟩ := hu.localize x
  obtain ⟨B,hB,hB',hb⟩ := hv.dominated n N
  refine ⟨B,hB,hB',?_⟩
  filter_upwards [he.eventuallyEq_nhds] with y hy
  intro k i hi
  have hc : coeff u k =ᶠ[𝓝 y] coeff v k := hy.fun_comp fun f => avg f k
  rw [(hc.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hb y k i hi

end Smooth
end BerryTabor.Toroidal.Angular
