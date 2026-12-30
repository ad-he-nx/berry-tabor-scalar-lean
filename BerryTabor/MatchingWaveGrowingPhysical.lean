module

public import BerryTabor.MatchingWaveGrowingLimit

@[expose] public section


/-!
# Elliptic limit and exact matrix formula on Haar L² of the flat torus

The maximal diagonal domain contains every Fourier character. No action
cutoff or angular truncation occurs in the resulting matrix elements.
-/

noncomputable section

namespace BerryTabor.Toroidal

open MeasureTheory Set Filter Topology
open IntegralActions (lattice coord Space)
open Rare.Box (Point Label)
open Matching (TorusSpace)
open Symbol (order)
open scoped Classical

local instance growingMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance growingProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {f : Point d → ℝ}

namespace RapidModes.GrowingLower

variable (A : GrowingLower f) (θ : Offset d) (h : ℝ)

/-- The physical operator on Haar L², with the flat twist incorporated
in the shifted actions. -/
def physical : TorusSpace (Fin d) →ₗ.[ℂ] TorusSpace (Fin d) :=
  transport (torusUnitary d) (A.full θ h)

theorem physical_enumerates (I : Set ℝ) (X : Spectrum) :
    Enumerates (A.physical θ h) I X ↔ Enumerates (A.full θ h) I X :=
  transport_enumerates _ _ _ _

theorem physical_dom (z : Label d) :
    UnitAddTorus.mFourierLp 2 z ∈ (A.physical θ h).domain := by
  rw [physical,transport_dom,torusUnitary_mode]
  exact Matching.multiplier_dom _ _ ((),integerAction d z)

theorem physical_basis (z : Label d) :
    torusUnitary d (A.physical θ h ⟨_,A.physical_dom θ h z⟩) =
      (f (location θ h ((),integerAction d z)) : ℂ) • e () (integerAction d z) +
        ((f (location θ h ((),integerAction d z)) + A.c : ℝ) : ℂ) •
          A.coupling θ h (e () (integerAction d z)) := by
  let i : Index d := ((),integerAction d z)
  have hi : basis Unit (lattice d) i ∈ (A.full θ h).domain :=
    Matching.multiplier_dom _ _ i
  exact (transport_apply_of_eq (torusUnitary d) (A.full θ h) ⟨_,A.physical_dom θ h z⟩
    ⟨_,hi⟩ (torusUnitary_mode d z)).trans (relative_basis _ _ _ _ i)

/-- Weyl midpoint formula with all off-diagonal harmonics included. -/
theorem physical_entry (hh : |h| ≤ 1) (z w : Label d) :
    inner ℂ (UnitAddTorus.mFourierLp 2 (z+w))
      (A.physical θ h ⟨_,A.physical_dom θ h z⟩) =
      (if w = 0 then (f (location θ h ((),integerAction d z)) : ℂ) else 0) +
      ∑ i ∈ Finset.Ico 1 (order d), (h:ℂ)^i *
        A.a i () (mid θ h (integerAction d w) () (integerAction d z)) (integerAction d w) := by
  rw [← (torusUnitary d).inner_map_map,torusUnitary_mode,A.physical_basis,
    inner_add_right,diagonal_entry,integerAction_add,inner_smul_right,A.coupling_entry θ hh]

end RapidModes.GrowingLower

namespace RapidModes

variable {a b : ℝ} {W : Set (Point d)} {A : GrowingLower f}
    {V : PhaseWindow volume f a b} {hν : V.band.ν ≪ volume}
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def GrowingPhysicalStatistics (V : PhaseWindow volume f a b)
    (hν : V.band.ν ≪ volume) (P : ℝ → G →ₗ.[ℂ] G) : Prop :=
  (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h) ∧ Nonempty (DiscreteBasis (P h))) ∧
  (∃ X : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (X h)) ∧
  ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (Y h)) →
      Tendsto (fun h => V.absoluteLaw hν (Y h) (h^d))
        (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

theorem GrowingStatistics.transport {P : ℝ → State d →ₗ.[ℂ] State d}
    (hs : GrowingStatistics V hν P) (U : ℝ → G ≃ₗᵢ[ℂ] State d) :
    GrowingPhysicalStatistics V hν (fun h => Toroidal.transport (U h) (P h)) := by
  obtain ⟨hp,⟨X,hX⟩,hl⟩ := hs
  exact ⟨hp.mono fun h hh => ⟨transport_sa _ hh.1,hh.2.map (fun D => D.transport (U h))⟩,
    ⟨X,hX.mono fun _ hx => (transport_enumerates _ _ _ _).mpr hx⟩,
    fun Y hY => hl Y (hY.mono fun _ hy => (transport_enumerates _ _ _ _).mp hy)⟩

def GrowingPhysicalLimit (A : GrowingLower f) (W : Set (Point d)) :=
  (∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) → ∀ a b (V : PhaseWindow volume f a b),
    f ⁻¹' Icc a b ⊆ W → ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset d,
      GrowingPhysicalStatistics V hν (A.physical θ) ∧
      ∀ R : ℝ → Operator d, (∀ h, IsSelfAdjoint (R h)) →
        Tendsto (fun h => ‖R h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) →
          GrowingPhysicalStatistics V hν (fun h => transport (torusUnitary d) (A.withTail θ R h))

theorem GrowingLimit.physical (hl : GrowingLimit A W) : GrowingPhysicalLimit A W := by
  intro hf a b V hw
  obtain ⟨hν,hs⟩ := hl hf a b V hw
  exact ⟨hν,fun θ => ⟨(hs θ).1.transport (fun _ => torusUnitary d),
    fun R hr hn => ((hs θ).2 R hr hn).transport (fun _ => torusUnitary d)⟩⟩

theorem GrowingLower.physical_limit (A : GrowingLower f) (hd : 0 < d)
    (hc : ∀ m : ℕ, Limit (A.cut m) W f) : GrowingPhysicalLimit A W :=
  (A.limit hd hc).physical

end RapidModes
end BerryTabor.Toroidal
