module

public import BerryTabor.ConcentrationTaylorCoeff

@[expose] public section


/-!
# A summable majorant uniform in the semiclassical parameter

The Fourier coefficient estimates are uniform on each bounded h-interval.
They give norm convergence of the actual angular series at every h and
summable Taylor error bounds as h tends to zero.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.SmoothLower

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open scoped ContDiff

variable {d k : ℕ} (A : SmoothLower d k) (H : Batch.FunctionSpace d) (hb : A.Bounds H)

include hb

theorem uniform_decay (i N : ℕ) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, |h| ≤ M → ∀ x q,
      ‖A.value H i h x q‖ * (1+‖q‖)^N ≤ B := by
  obtain ⟨C,hC,hc⟩ := hb i N M
  obtain ⟨D,hD,hd⟩ := hb i 0 M
  refine ⟨max D (C * factor d ^ N) * 2^N,
    mul_nonneg (hD.trans (le_max_left _ _)) (by positivity),fun h hm x q => ?_⟩
  have hh : ContDiff ℝ ∞ (A.eval H i h x ∘ project) :=
    (A.at_time H i h).comp (contDiff_const.prodMk contDiff_id)
  have hf : Continuous (complex (A.eval H i h) x) :=
    Complex.ofRealCLM.continuous.comp (A.angular H i h x)
  apply avg_decay hf (Complex.ofRealCLM.contDiff.comp hh) hC _ _ q
  · intro y
    change ‖iteratedFDeriv ℝ N (Complex.ofRealLI ∘ (A.eval H i h x ∘ project)) y‖ ≤ C
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hh.contDiffAt (by simp)]
    exact hc h hm x y
  intro y
  rw [complex,Complex.norm_real]
  simpa only [norm_iteratedFDeriv_zero,Function.comp_apply] using hd h hm x y

theorem dominated (i : ℕ) (M : ℝ) :
    ∃ B : lattice d → ℝ, Summable B ∧ (∀ q, 0 ≤ B q) ∧ ∀ h : ℝ, |h| ≤ M →
      ∀ x q, ‖A.value H i h x q‖ ≤ B q := by
  let p := Module.finrank ℤ (lattice d) + 1
  obtain ⟨C,hC,hc⟩ := A.uniform_decay H hb i p M
  refine ⟨fun q => C * ((1+‖q‖)^p)⁻¹,
    (RapidModes.summable_weight (lattice d) (Nat.lt_succ_self _)).mul_left _,
    fun q => by positivity,fun h hm x q => ?_⟩
  dsimp only
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact hc h hm x q

theorem controlled (i : ℕ) (h : ℝ) : RapidModes.Controlled (modes (A.eval H i h)) := by
  obtain ⟨B,hB,hB',ha⟩ := A.dominated H hb i |h|
  exact ⟨B,hB,hB',fun q _ x => ha h le_rfl x q⟩

theorem within (i : ℕ) {h s : ℝ} (hh : 0 < h) (hs : s ∈ Icc 0 h)
    (x : Space d) (q : lattice d) :
    iteratedDerivWithin i (fun t => A.value H 0 t x q) (Icc 0 h) s =
      A.value H i s x q := by
  have hc : ContDiff ℝ i (fun t => A.value H 0 t x q) :=
    (A.smooth_value H 0 x q).of_le (by simp)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh) hc.contDiffAt hs,
    A.iterated_value H hb]

theorem within_poly (n : ℕ) {h : ℝ} (hh : 0 < h) (x : Space d) (q : lattice d) :
    taylorWithinEval (fun t => A.value H 0 t x q) n (Icc 0 h) 0 h =
      ∑ i ∈ Finset.range (n+1), h^i • (A.lower H hb).a (i+1) () x q := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_zero,A.within H hb i hh (left_mem_Icc.mpr hh.le),A.poly_value,smul_smul,mul_comm]

theorem pointwise (n : ℕ) :
    ∃ B : lattice d → ℝ, Summable B ∧ (∀ q, 0 ≤ B q) ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x q,
        ‖A.value H 0 h x q - ∑ i ∈ Finset.range (n+1), h^i • (A.lower H hb).a (i+1) () x q‖ ≤
          B q * h^(n+1) := by
  obtain ⟨C,hC,hC',hc⟩ := A.dominated H hb (n+1) 1
  refine ⟨fun q => C q / (n.factorial:ℝ),hC.div_const _,
    fun q => div_nonneg (hC' q) (by positivity),fun h hh hm x q => ?_⟩
  have hs : ContDiff ℝ ((n : ℕ∞ω) + 1) (fun s => A.value H 0 s x q) :=
    (A.smooth_value H 0 x q).of_le (by simp)
  have he (t : ℝ) (ht : t ∈ Icc 0 h) :
      ‖iteratedDerivWithin (n+1) (fun s => A.value H 0 s x q) (Icc 0 h) t‖ ≤ C q := by
    rw [A.within H hb _ hh ht]
    exact hc t ((abs_of_nonneg ht.1).trans_le (ht.2.trans hm)) x q
  have ht := taylor_mean_remainder_bound hs.contDiffOn (right_mem_Icc.mpr hh.le) he
  rw [sub_zero,A.within_poly H hb n hh] at ht
  rw [div_mul_eq_mul_div]
  exact ht

end BerryTabor.Toroidal.Angular.SmoothLower
