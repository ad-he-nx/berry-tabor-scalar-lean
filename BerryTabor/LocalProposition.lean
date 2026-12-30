module

public import BerryTabor.Reference

@[expose] public section


/-! # The uniform local assertion with integrable physical reference weights -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology

/-- The order of quantifiers permits choosing the shift and reference
weight after the Hamiltonian is known. The estimate holds through all h. -/
theorem ShiftedBlocks.local_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {good : Ω → Prop} {X : Ω → ℝ → Shift m → Spectrum} {r : Ω → Profile}
    (G : ShiftedBlocks μ n good X r)
    (hb : ∀ᵐ ω ∂μ, good ω → ∀ s : ℝ → Shift m,
      BoundedMass (n+2) (fun h => X ω h (s h))) :
    ∀ᵐ ω ∂μ, good ω → ∀ p : Test, ∀ w : ℝ → ℝ, Integrable w →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u : Shift m,
      |(∫ e, w e * physicalTest p (X ω h u) (h^(n+2)) e) -
        ∫ e, w e * (r ω).laplace p e| < ε := by
  filter_upwards [G.rational, hb] with ω hr hh
  intro hg p w hw ε hε
  simp only [← Real.dist_eq]
  exact uniform_of_sections (f := fun h u => ∫ e, w e * physicalTest p (X ω h u) (h^(n+2)) e)
    (fun s => Reference.signed (hr hg s (hh hg s)) p hw) hε

end BerryTabor
