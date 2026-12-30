module

public import BerryTabor.StationaryPhase

@[expose] public section


/-! # Locality of the expansion and uniformity on compact families -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform RealInnerProductSpace
open Complex hiding exp continuous_exp

variable {m : ℕ}


open LineDeriv

variable (q : Fin m → ℝ) {a b : Amp m} {x : E m}

theorem derivative_germ (v : E m) (he : (a : E m → ℂ) =ᶠ[𝓝 x] b) :
    (fun y => (∂_{v} a) y) =ᶠ[𝓝 x] fun y => (∂_{v} b) y := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.lineDerivOp_apply_eq_fderiv,
    hy.fderiv_eq]

theorem lap_germ (he : (a : E m → ℂ) =ᶠ[𝓝 x] b) :
    (⇑(lap q a)) =ᶠ[𝓝 x] ⇑(lap q b) := by
  have hh (i : Fin m) := derivative_germ (axis i) (derivative_germ (axis i) he)
  filter_upwards [eventually_all.mpr hh] with y hy
  simp only [lap,sum_apply,smul_apply,ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : ℂ => (I / (4 * π * q i)) • z) (hy i)

theorem jet_germ (he : (a : E m → ℂ) =ᶠ[𝓝 0] b) (j : ℕ) :
    jet q a j = jet q b j := by
  have hh (n : ℕ) : (⇑((lap q ^ n) a)) =ᶠ[𝓝 0] ⇑((lap q ^ n) b) := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      exact lap_germ q ih
  rw [jet,jet,(hh j).eq_of_nhds]

theorem continuous_mass : Continuous (mass (m := m)) := by
  have hf : Continuous (fun a : Amp m => 𝓕⁻ a) := FourierTransform.continuous_fourierInv
  simpa only [SchwartzMap.norm_toLp_one,Function.comp_def] using!
    (SchwartzMap.continuous_toLp (p := 1) (μ := (volume : Measure (E m)))).norm.comp hf

theorem uniform (hq : ∀ i, q i ≠ 0) (k : ℕ) {S : Set (Amp m)} (hc : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ S, ∀ h : ℝ, 0 < h →
      ‖integral q a h - series q a k h‖ ≤ B * h^k := by
  obtain ⟨B,hB⟩ := hc.bddAbove_image
    (continuous_mass.comp ((lap q)^k).continuous).continuousOn
  exact ⟨max B 0,le_max_right _ _,fun f hf _ hh =>
    (stationary_phase q f hq k hh).trans (mul_le_mul_of_nonneg_right
      ((hB (mem_image_of_mem _ hf)).trans (le_max_left _ _)) (pow_nonneg hh.le _))⟩

end BerryTabor.Stationary
