module

public import BerryTabor.PacketMap

@[expose] public section


/-! # A priori operator estimates sufficient for the band count -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ}
    {a b : ℝ} {S : ℝ → SpectralBand} {d : ℕ}
open Toroidal

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {P : Y →ₗ.[ℂ] Y} {t ε : ℝ}

variable [CompleteSpace Y]

structure Resolution (μ : Measure X) (H : X → ℝ) (a b : ℝ)
    (d : ℕ) (Q : ℝ → Y →ₗ.[ℂ] Y) : Prop where
  neighborhood : ∃ t : ℝ, 0 < t ∧ μ (H ⁻¹' Icc (a-t) (b+t)) ≠ ⊤
  packets : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
    Nonempty (Packet.Tight μ H (Q h) (max |a| |b|) (h^d) ε)

theorem Resolution.localized {Q : ℝ → Y →ₗ.[ℂ] Y} (h : Resolution μ H a b d Q)
    (hd : DiscreteFamily Q) : LocalizedBand μ H a b d (bands Q a b) := by
  refine ⟨h.neighborhood,.of_forall fun _ => physicalBand_interval _ _ _,?_⟩
  intro ε hε
  filter_upwards [h.packets ε hε,hd] with r hr hs
  rw [bands,physicalBand,dite_eq_left hs.2]
  exact hr.some.frame hs.2.some

end BerryTabor
