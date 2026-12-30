module

public import BerryTabor.PacketPhysical
public import BerryTabor.PacketScalar
public import BerryTabor.RareRapidHilbert

@[expose] public section


/-! # The general phase-space theorem with local comparison and a resolution of identity -/
noncomputable section
namespace BerryTabor.PhaseAtlas

open Filter MeasureTheory Set Topology Toroidal
open Rare.Box (Point)
open scoped ContDiff

variable {b n : ℕ} {X Y : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {O : ℕ → Set (Point (n+2))} {P : ActionPartition μ W O}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (A : PhaseAtlas P b) (p : ℕ → RapidModes.Recipe (n+2))

def Analytic (u : A.fixed) {a c : ℝ} (V : PhaseWindow μ (A.energy u) a c)
    (Q : ℝ → Y →ₗ.[ℂ] Y) :=
  DiscreteFamily Q ∧ Resolution μ (A.energy u) a c (n+2) Q ∧
  A.atlas.OperatorComparison p u V.band Q


/-- The non-probabilistic hypotheses only involve the original operator, a
tight phase-space packet transform and fixed action cutoffs. -/
theorem poisson (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] :
    Prevalent A.shift (fun u => A.atlas.regular u ∧
      ∀ a c (V : PhaseWindow μ (A.energy u) a c), A.energy u ⁻¹' Icc a c ⊆ W →
        ∃ hν : V.band.ν ≪ volume, ∀ Q : ℝ → Y →ₗ.[ℂ] Y, A.Analytic p u V Q →
          (∃ Z : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q h) (Icc a c) (Z h)) ∧
          ∀ Z : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q h) (Icc a c) (Z h)) →
            Tendsto (fun h => V.absoluteLaw hν (Z h) (h^(n+2)))
              (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) := by
  obtain ⟨D,hD,hp,hk⟩ :=
    A.atlas.packet_scalar p A.shift_continuous P A.energy A.energy_action
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro a c V hw
  obtain ⟨hν,hl⟩ := (hp u hu).2 a c V hw
  refine ⟨hν,?_⟩
  rintro Q ⟨hd,hr,hc⟩
  exact ⟨⟨_,hd.read a c⟩,fun Z hz =>
    hl (bands Q a c) (hr.localized hd) (hc.localComparison hd) Z (hd.multiplicity hz)⟩

end BerryTabor.PhaseAtlas
