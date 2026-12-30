module

public import BerryTabor.SamplingDetect

@[expose] public section


/-! # A local inverse to sampling, through arbitrary finite order -/
noncomputable section
namespace BerryTabor.Sampling
open Set Filter Topology IntegralActions Toroidal
open scoped ContDiff
variable {d n : ℕ} {x : Space d} {f g : ℝ × Space d → ℂ}

variable {r : ℝ → Space d}

theorem vanish {a : ℕ → ℂ} {b : ℝ → ℂ} (hb : Continuous b)
    (ht : ∀ h : ℝ, 0 < h → (∑ i ∈ Finset.range n, (h:ℂ)^i * a i) = (h:ℂ)^n * b h) :
    ∀ i < n, a i = 0 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hz : a 0 = 0 := by
      have hh : (fun h : ℝ => ∑ i ∈ Finset.range (n+1), (h:ℂ)^i * a i) =ᶠ[𝓝[>] 0]
          fun h => (h:ℂ)^(n+1) * b h := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        exact ht h hh
      have h₁ : Continuous (fun h : ℝ => ∑ i ∈ Finset.range (n+1), (h:ℂ)^i * a i) := by fun_prop
      have h₂ : Continuous (fun h : ℝ => (h:ℂ)^(n+1) * b h) := by fun_prop
      have he := tendsto_nhds_unique
        (((h₁.tendsto 0).mono_left nhdsWithin_le_nhds).congr' hh)
        ((h₂.tendsto 0).mono_left nhdsWithin_le_nhds)
      rw [Finset.sum_range_succ'] at he
      simpa using he
    have hh : ∀ h : ℝ, 0 < h → (∑ i ∈ Finset.range n, (h:ℂ)^i * a (i+1)) =
        (h:ℂ)^n * b h := by
      intro h hp
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')
      have he := ht h hp
      rw [Finset.sum_range_succ',hz,mul_zero,add_zero] at he
      rw [Finset.mul_sum]
      simpa only [pow_succ',mul_assoc] using he
    rintro (_|i) hi
    · exact hz
    exact ih (a := fun i => a (i+1)) hh i (Nat.lt_of_succ_lt_succ hi)

theorem coefficients {a : ℕ → Space d → ℂ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hr : Bounded r) (hs : Small r x n
      (fun z => ∑ i ∈ Finset.range n, (z.1:ℂ)^i * a i z.2)) :
    ∀ i < n, a i x = 0 := by
  have hc : ContDiff ℝ ∞ (fun z : ℝ × Space d =>
      ∑ i ∈ Finset.range n, (z.1:ℂ)^i * a i z.2) :=
    ContDiff.sum fun i _ =>
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow _).mul ((ha i).comp contDiff_snd)
  obtain ⟨g,hg,he⟩ := hs.gain hr hc
  refine vanish (a := fun i => a i x) (b := fun h => g (h,0)) (by fun_prop) ?_
  intro h hh
  simpa only [smul_zero,add_zero] using he h hh 0

end BerryTabor.Sampling
