module

public import BerryTabor.RareWave
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section


/-!
# Taylor expansion of a Weyl product of two fixed modes

Repeated differentiation in the semiclassical parameter gives a sum
of products of directional derivatives in action space. This supplies a
remainder bound uniform in every action, with no restriction on the
size of the parameter. No derivative estimate loses compact support for
the coefficients at zero.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : J → E → ℂ}

/-- The product rule before division by the Taylor factorial. -/
def interaction : ℕ → (J → E → ℂ) → (J → E → ℂ) → E → E → ℝ → J → E → ℂ
  | 0, f, g, k, l => convolution f g k l
  | i+1, f, g, k, l =>
    interaction i (directional f ((1/2 : ℝ) • l)) g k l +
    interaction i f (directional g (-((1/2 : ℝ) • k))) k l

def term (f g : J → E → ℂ) (k l : E) (i : ℕ) : J → E → ℂ :=
  (i.factorial : ℝ)⁻¹ • interaction i f g k l 0

lemma term_zero (f g : J → E → ℂ) (k l : E) : term f g k l 0 = f * g := by
  simp [term,interaction,convolution_zero]

lemma term_one (f g : J → E → ℂ) (k l : E) (j : J) (x : E) :
    term f g k l 1 j x = (1/2 : ℝ) •
      (fderiv ℝ (f j) x l * g j x - f j x * fderiv ℝ (g j) x k) := by
  simp [term,interaction,convolution_zero,directional,map_smul]
  ring

namespace Good

theorem interaction_good (hf : Good f) (hg : Good g) (k l : E) (i : ℕ) :
    Good (interaction i f g k l 0) := by
  induction i generalizing f g with
  | zero =>
    rw [interaction,convolution_zero]
    exact hf.mul hg
  | succ i ih =>
    rw [interaction,Pi.add_apply]
    exact (ih (hf.directional _) hg).add (ih hf (hg.directional _))

theorem term_good (hf : Good f) (hg : Good g) (k l : E) (i : ℕ) :
    Good (term f g k l i) :=
  (hf.interaction_good hg k l i).smul _

theorem interaction_bound [Fintype J] (hf : Good f) (hg : Good g) (k l : E) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h j x, ‖interaction i f g k l h j x‖ ≤ C := by
  induction i generalizing f g with
  | zero =>
    obtain ⟨A,hA,ha⟩ := hf.bound
    obtain ⟨B,hB,hb⟩ := hg.bound
    refine ⟨A*B,mul_nonneg hA hB,fun h j x => ?_⟩
    rw [interaction,convolution,norm_mul]
    exact mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _) hA
  | succ i ih =>
    obtain ⟨A,hA,ha⟩ := ih (hf.directional ((1/2 : ℝ) • l)) hg
    obtain ⟨B,hB,hb⟩ := ih hf (hg.directional (-((1/2 : ℝ) • k)))
    refine ⟨A+B,add_nonneg hA hB,fun h j x => ?_⟩
    rw [interaction,Pi.add_apply,Pi.add_apply,Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (ha _ _ _) (hb _ _ _))

theorem convolution_smooth (hf : Good f) (hg : Good g) (k l : E) (j : J) (x : E) :
    ContDiff ℝ ∞ (fun h => convolution f g k l h j x) := by
  have ha : ContDiff ℝ ∞ (fun h : ℝ => x + (h/2) • l) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun h : ℝ => x - (h/2) • k) := by fun_prop
  exact ((hf.smooth j).comp ha).mul ((hg.smooth j).comp hb)

theorem interaction_deriv (hf : Good f) (hg : Good g) (k l : E)
    (j : J) (x : E) (h : ℝ) (i : ℕ) :
    HasDerivAt (fun t => interaction i f g k l t j x)
      (interaction (i+1) f g k l h j x) h := by
  induction i generalizing f g with
  | zero =>
    have hh : HasDerivAt (fun t : ℝ => t/2) (1/2 : ℝ) h :=
      (hasDerivAt_id' h).div_const 2
    have ha := ((hf.smooth j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt h
      ((hh.smul_const l).const_add x)
    have hb := ((hg.smooth j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt h
      ((hh.smul_const k).const_sub x)
    exact ha.mul hb
  | succ i ih =>
    exact (ih (hf.directional ((1/2 : ℝ) • l)) hg).add
      (ih hf (hg.directional (-((1/2 : ℝ) • k))))

theorem interaction_eq (hf : Good f) (hg : Good g) (k l : E)
    (j : J) (x : E) (i : ℕ) :
    iteratedDeriv i (fun t => convolution f g k l t j x) =
      fun t => interaction i f g k l t j x := by
  induction i with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun h => (hf.interaction_deriv hg k l j x h i).deriv


lemma interaction_within (hf : Good f) (hg : Good g) (k l : E)
    (j : J) (x : E) (i : ℕ) {h t : ℝ} (hh : 0 < h) (ht : t ∈ Icc 0 h) :
    iteratedDerivWithin i (fun s => convolution f g k l s j x) (Icc 0 h) t =
      interaction i f g k l t j x := by
  have hc : ContDiff ℝ i (fun s => convolution f g k l s j x) :=
    (hf.convolution_smooth hg k l j x).of_le (by simp)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh) hc.contDiffAt ht,
    hf.interaction_eq hg]

theorem polynomial_eq (hf : Good f) (hg : Good g) (k l : E)
    (n : ℕ) {h : ℝ} (hh : 0 < h) (j : J) (x : E) :
    taylorWithinEval (fun s => convolution f g k l s j x) n (Icc 0 h) 0 h =
      ∑ i ∈ Finset.range (n+1), h^i • term f g k l i j x := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_zero,hf.interaction_within hg k l j x i hh (left_mem_Icc.mpr hh.le),term,
    Pi.smul_apply,Pi.smul_apply,smul_smul,mul_comm]

/-- A common remainder bound holds at every positive parameter. -/
theorem taylor_pos [Fintype J] (hf : Good f) (hg : Good g) (k l : E) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ j x,
      ‖convolution f g k l h j x - ∑ i ∈ Finset.range K, h^i • term f g k l i j x‖ ≤ C*h^K := by
  cases K with
  | zero =>
    obtain ⟨C,hC,hc⟩ := hf.interaction_bound hg k l 0
    exact ⟨C,hC,fun h _ j x => by simpa [interaction] using hc h j x⟩
  | succ n =>
    obtain ⟨C,hC,hc⟩ := hf.interaction_bound hg k l (n+1)
    refine ⟨C/(n.factorial:ℝ),by positivity,fun h hh j x => ?_⟩
    have hs : ContDiff ℝ ((n : ℕ∞ω) + 1) (fun s => convolution f g k l s j x) :=
      (hf.convolution_smooth hg k l j x).of_le (by simp)
    rw [← hf.polynomial_eq hg k l n hh j x]
    have hb (t : ℝ) (ht : t ∈ Icc 0 h) :
        ‖iteratedDerivWithin (n+1) (fun s => convolution f g k l s j x) (Icc 0 h) t‖ ≤ C := by
      rw [hf.interaction_within hg k l j x _ hh ht]
      exact hc _ _ _
    have ht := taylor_mean_remainder_bound hs.contDiffOn (right_mem_Icc.mpr hh.le) hb
    rw [sub_zero] at ht
    rw [div_mul_eq_mul_div]
    exact ht

theorem taylor [Fintype J] (hf : Good f) (hg : Good g) (k l : E) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j x,
      ‖convolution f g k l h j x - ∑ i ∈ Finset.range K, h^i • term f g k l i j x‖ ≤ C*h^K := by
  obtain ⟨C,hC,hc⟩ := hf.taylor_pos hg k l K
  exact ⟨C,hC,by filter_upwards [self_mem_nhdsWithin] with h hh; exact hc h hh⟩

end Good
end BerryTabor.Toroidal
