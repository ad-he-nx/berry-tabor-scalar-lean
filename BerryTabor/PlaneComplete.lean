module

public import BerryTabor.PlaneProduct
public import BerryTabor.PlaneSpatial

@[expose] public section


/-!
# Local complete symbols of the operator applied to a spatial cutoff

Test a single modulation of the fixed spatial cutoff. The local
symbol only has to reproduce these tests up to a uniform error on
each compact frequency set. This permits finite Taylor truncations.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d : ℕ} {a : Left.Data d → ℂ}
variable {X M : Type} [MeasurableSpace M] {m : Measure M}
    {U : Source m d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {N : ℕ}
    {H : X → ℝ} {ρ : Cut (E d)}

structure Complete (U : Source m d X) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (H : X → ℝ) (ρ : Cut (E d)) (N : ℕ) where
  B : Spatial d
  leading : ∀ w, B.val (0,w) = (H (U.physical w) : ℂ) * (bump ρ).val (0,w)
  symbol : ∀ K : Set (E d), IsCompact K →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ r : E d → Lp ℂ 2 m, Continuous r ∧ (∀ ξ ∈ K, ‖r ξ‖ ≤ C*h^(N+d)) ∧
        ∀ s, h • s ∈ K → (U.insert ((bump ρ).packet h s),
          U.insert (B.packet h s) + r (h • s)) ∈ (P h).graph

namespace Complete
variable (L : Complete U P H ρ N) (χ : Cut ℝ) (τ : Cut (E d))

def test (hχ : ∀ᶠ h in 𝓝 (0:ℝ), χ.val h = 1) : Test U P N where
  a := (bump ρ).cut χ τ
  b := L.B.cut χ τ
  ha := (bump ρ).smooth_cut χ τ
  hb := L.B.smooth_cut χ τ
  ka := (bump ρ).compact_cut χ τ
  kb := L.B.compact_cut χ τ
  point := by
    obtain ⟨C,hC,hc⟩ := L.symbol _ τ.compact
    have hτ := τ.smooth.continuous
    refine ⟨fun ξ => C * τ.val ξ,continuous_const.mul hτ,?_,?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact τ.compact ?_
      exact fun _ hx => subset_closure (right_ne_zero_of_mul hx)
    filter_upwards [hc, hχ.filter_mono nhdsWithin_le_nhds] with h hh ht
    intro hp
    obtain ⟨r,hr,hb,he⟩ := hh
    refine ⟨fun ξ => (τ.val ξ : ℂ) • r ξ,by fun_prop,?_,?_,?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact τ.compact ?_
      intro ξ hξ
      exact subset_closure (show τ.val ξ ≠ 0 from fun e => hξ (by simp [e]))
    · intro ξ
      by_cases hx : τ.val ξ = 0
      · simp [hx]
      rw [norm_smul,Complex.norm_real,norm_mul,Real.norm_of_nonneg hC]
      exact (mul_le_mul_of_nonneg_left (hb ξ (subset_closure hx)) (norm_nonneg _)).trans_eq
        (by ring)
    · intro s
      rw [Spatial.cut_vector,Spatial.cut_vector,ht,one_mul,map_smul,map_smul,← smul_add]
      by_cases hx : τ.val (h • s) = 0
      · simp only [hx,Complex.ofReal_zero,zero_smul]
        exact (P h).graph.zero_mem
      exact (P h).graph.smul_mem _ (he s (subset_closure hx))

end Complete
end BerryTabor.Canonical.Transport.Plane
