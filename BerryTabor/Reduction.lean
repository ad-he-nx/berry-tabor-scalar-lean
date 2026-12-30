module

public import BerryTabor.ChartModel
public import BerryTabor.RarePhysical
public import BerryTabor.ConcentrationTrial

@[expose] public section


/-!
# Scalar reduction in dimension n + 2

The weak law below concerns a fixed realization and random translation
only. The exceptional set does not depend on the accepted chart family,
the volume tolerance, the Laplace test, or the energy interval.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology

namespace Candidates

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : Candidates Ω) {n : ℕ}

/-- The probabilistic inputs. The same product exposure is used for all
intervals. Each geometric bound is required only on the regularity event. -/
def Blocks (μ : Measure Ω) (n : ℕ) : Prop :=
  ∀ k, ∃ (E : ℝ → Exposure μ) (C K : ℝ) (m : ℕ), 0 < C ∧ 0 < K ∧ 2 ≤ m ∧
    (∀ᶠ h : ℝ in 𝓝[>] 0, (E h).Sizes (dyadicScale h) m C K (h^(n+2))) ∧
    (∀ᵐ ω ∂μ, D.good k ω →
      MeshCoupled (n+2) (D.X k ω) (fun h => (E h).sample ω) ∧
      ∀ (l u : ℚ) (hlu : (l:ℝ) < u), Nonempty (Rare.Scale.Estimates
        (Band.physical hlu) (D.r k ω).r n (fun h => (E h).realized ω)))

theorem trials (H : D.Blocks μ n) : D.Trials μ (n+2) := by
  intro k a b hab p
  obtain ⟨E,C,K,m,hC,hK,hm,hs,hh⟩ := H k
  apply Trial.of_exposures E _ p hC hK hm hs
  filter_upwards [hh] with ω hω
  intro hg
  obtain ⟨hc,he⟩ := hω hg
  obtain ⟨q⟩ := he a b (by exact_mod_cast hab)
  exact ⟨q.smallBlocks p,hc⟩

/-- The non-probabilistic hypotheses for an admissible outcome. -/
structure Geometry (n : ℕ) (ω : Ω) (V : PhaseBand) (S : ℝ → SpectralBand) : Prop where
  band : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc V.a V.b
  weyl : Weyl (n+2) (fun h => (S h).read) V.mass
  charts : ∀ ε : ℝ, ∀ hε : 0 < ε, ∃ k, D.good k ω ∧
    V.mass - (D.r k ω).volumeOn V.a V.b ≤ ε ∧
    ∃ G : ChartModel (n+2) V (D.r k ω), D.X k ω = G.grid ∧ G.NormalForms S (by omega) hε

omit [MeasurableSpace Ω] in
theorem Geometry.absolute {D : Candidates Ω} {ω : Ω} {V : PhaseBand}
    {S : ℝ → SpectralBand} (H : D.Geometry n ω V S) : V.ν ≪ volume := by
  apply V.ac
  intro ε hε
  obtain ⟨k,_,hc,G,_,_⟩ := H.charts ε hε
  exact ⟨D.r k ω, G.contained_volume,hc⟩


theorem reduction (H : D.Blocks μ n) :
    ∀ᵐ ω ∂μ, ∀ (V : PhaseBand) (S : ℝ → SpectralBand),
      D.Geometry n ω V S → V.Conclusion (n+2) S := by
  have hd : 0 < n+2 := by omega
  filter_upwards [D.weak hd (D.trials H)] with ω hω
  intro V S hG
  have hc := V.cumulative hG.absolute
  have hm : hc.band.mass = V.mass := by
    change V.F V.b - V.F V.a = _
    rw [V.bottom hG.absolute, V.top, add_sub_cancel_left]
  refine V.conclusion_of_weak hG.absolute (hω _ _ _ _ hc.physical (hm.symm ▸ hG.weyl) ?_)
  intro ε hε
  obtain ⟨k,hk,hcover,G,he,hN⟩ := hG.charts ε hε
  refine ⟨k,hk,V.dominates hG.absolute G.contained_volume, hm.symm ▸ hcover,?_⟩
  rw [he,hm]
  exact G.sites hd hε hN hcover

end Candidates
end BerryTabor
