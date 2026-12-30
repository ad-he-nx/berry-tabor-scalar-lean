module

public import BerryTabor.MovingLaw
public import BerryTabor.JetEstimates
public import BerryTabor.RareJetBatch

@[expose] public section


/-! # Simultaneous laws for translated lattices with local lower-order rules -/
noncomputable section
namespace BerryTabor.Jet
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Rare.Box.UnitGrid (profile)
open Batch Batch.Moving

variable {m d n : ℕ}

def proposed (T : Fin m → Rule d) (H : Fin m → Point d → ℝ)
    (N : ℕ) (ξ : Ω m d) (h : ℝ) (k : Fin m) :=
  (T k).symbol (Cube.proposed (H k) N (draw ξ k)) h

theorem smooth (T : Fin m → Rule d) (H : Fin m → Point d → ℝ)
    (N : ℕ) (hs : ∀ k, ContDiff ℝ ∞ (H k)) (ξ : Ω m d) :
    Smooth (proposed T H N ξ) :=
  fun i => (T i).symbol_smooth (Cube.smooth _ _ (hs i) _)

theorem sample_rounds (T : Fin m → Rule d) (H : Fin m → Point d → ℝ)
    (N : ℕ) (hs : ∀ k, ContDiff ℝ ∞ (H k)) (ξ : Ω m d) :
    RoundsTo d (Moving.grid (proposed T H N ξ)) (fun h u => (batchExposure T H N hs h u).sample ξ) := by
  obtain ⟨M,K,hM,he⟩ := Moving.rounds (smooth T H N hs ξ)
  refine ⟨M,K,hM,fun η hη => ?_⟩
  filter_upwards [he η hη,(meshPoint_tendsto d).eventually
    Rare.Box.UnitGrid.eventually_ready] with h hh hr
  intro u
  rw [Jet.sample T H N hs hr ξ]
  exact hh u

theorem complete_data (T : Rule (n+2)) (H : Point (n+2) → ℝ) (N : ℕ)
    (hs : ContDiff ℝ ∞ H) (ξ : Draw (n+2))
    (hp : Cube.Increasing (T.symbol (Cube.proposed H N ξ) 0)) :
    ∃ r : Profile, (volume.restrict (core 0 1)).map (T.symbol (Cube.proposed H N ξ) 0) =
      volume.withDensity (fun x => ENNReal.ofReal (r.r x)) ∧
      ∀ s : ℝ → Shift (n+2),
        Nonempty (Rare.Box.FullFamily (fun h => model T H N hs ξ h (s h)) r n) := by
  rw [Rule.symbol_zero] at hp ⊢
  obtain ⟨D,hD,hb⟩ := estimates T H N hs
  exact data_of_increasing T H N hs ξ hp D hD
    (hb.mono fun _ hx => hx ξ) (redraw_level T H N ξ)

theorem rational_ae (T : Fin m → Rule (n+2)) (H : Fin m → Point (n+2) → ℝ)
    (N : ℕ) (hs : ∀ k, ContDiff ℝ ∞ (H k)) :
    ∀ᵐ ξ ∂law m (n+2), Simultaneous (Jet.proposed T H N ξ) := by
  classical
  let f := Jet.proposed T H N
  let X := fun ξ => Moving.grid (f ξ)
  let good := fun ξ => ∀ k, Cube.Increasing (f ξ 0 k)
  have he (ξ) (hp : good ξ) (k) :=
    complete_data (T k) (H k) N (hs k) (draw ξ k) (hp k)
  let r := fun ξ k => if h : good ξ then (he ξ h k).choose else profile (f ξ 0 k)
  have hr (ξ) (hp : good ξ) (k) : r ξ k = (he ξ hp k).choose := dite_eq_left hp
  have hh (ξ) (hp : good ξ) (s : ℝ → Shift (m*(n+2))) (a b : ℝ) (hab : a < b) (p : Test) :
      SmallBlocks (Band.physical hab) (density (r ξ)) p (n+2)
        (fun h => (batchExposure T H N hs h (s h)).realized ξ) := by
    simp_rw [Jet.realized]
    apply Jet.small
    intro k
    rw [hr ξ hp k]
    exact ((he ξ hp k).choose_spec.2 (fun h => shift (s h) k)).some.smallBlocks hab p

  let G : ShiftedTests (law m (n+2)) n good X (fun ξ => density (r ξ)) :=
    ⟨batchExposure T H N hs,2*(n+2),(m:ℝ)+1,3^(n+2),by positivity,by positivity,by omega,Jet.sizes T H N hs,
      ae_of_all _ fun ξ hg => ⟨Jet.sample_rounds T H N hs ξ,hh ξ hg⟩⟩
  filter_upwards [G.rational] with ξ hξ
  intro hp s
  apply (hξ hp s (Moving.boundedMass (f ξ) s)).same_projection
  apply projection_sum
  intro k
  rw [hr ξ hp k,← Cube.project (f := Jet.proposed T H N ξ 0 k) ((Jet.smooth T H N hs ξ).each 0 k) (hp k)]
  exact (he ξ hp k).choose_spec.1.symm

end BerryTabor.Jet

