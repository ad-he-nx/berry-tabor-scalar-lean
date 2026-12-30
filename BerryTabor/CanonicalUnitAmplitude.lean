module

public import BerryTabor.CanonicalHalfDensity

@[expose] public section


/-! # Cutoff of the local inverse square root with controlled support -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} (W : Window F)

theorem Window.unit_amplitude :
    ∃ a : Input m → ℂ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ W.U ∧
      ∀ᶠ u in 𝓝 (focus q p t r), W.chart.density (W.di u) • (conj (a u) * a u) = 1 := by
  obtain ⟨b,hb,he⟩ := W.half_density
  let x := focus q p t r
  obtain ⟨χ,hχ,hk,hs,h1⟩ := Critical.smooth_mask (isCompact_singleton (x := x)) (U := W.U)
    (by simpa only [mem_singleton_iff,forall_eq] using W.near)
  let a := fun y => ((χ y * b y : ℝ) : ℂ)
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp (hχ.mul hb)
  have hi : Function.support a ⊆ tsupport χ := by
    exact fun y hy => subset_closure (show χ y ≠ 0 from fun e => hy (by simp [a,e]))
  refine ⟨a,ha,HasCompactSupport.of_support_subset_isCompact hk hi,
    (closure_minimal hi isClosed_closure).trans hs,?_⟩
  filter_upwards [he,h1 x rfl] with y hy hy'
  change χ y = 1 at hy'
  simp only [a,hy',one_mul,Complex.conj_ofReal,Complex.real_smul,← sq]
  exact_mod_cast hy

end BerryTabor.Canonical
