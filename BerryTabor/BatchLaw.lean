module

public import BerryTabor.BatchExposure
public import BerryTabor.RareBatch
public import BerryTabor.MatchingBatch

@[expose] public section


/-! # Superposition at the same energy for any finite number of action boxes -/
noncomputable section
namespace BerryTabor.Batch
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core Principal)
open Rare.Box.UnitGrid (profile)

variable {m d n : ℕ}

lemma realized (H : Fin m → Point d → ℝ) (N : ℕ) (ξ : Ω m d)
    (h : ℝ) (u : Shift (m*d)) :
    (exposure H N h u).realized ξ = model H N (draw ξ) h u := rfl

lemma sample_rounds (H : Fin m → Point d → ℝ) (N : ℕ) (ξ : Ω m d)
    (hs : ∀ k, ContDiff ℝ ∞ (H k)) :
    RoundsTo d (grid (proposed H N ξ)) (fun h u => (exposure H N h u).sample ξ) := by
  obtain ⟨M,K,hM,he⟩ := rounds (H := proposed H N ξ)
    (fun k => Cube.smooth _ _ (hs k) _)
  refine ⟨M,K,hM,fun η hη => ?_⟩
  filter_upwards [he η hη,(meshPoint_tendsto d).eventually
    Rare.Box.UnitGrid.eventually_ready] with h hh hr
  intro u
  rw [sample H N hr ξ]
  exact hh u

lemma projection_sum {r s : Fin m → Profile}
    (h : ∀ k, volume.withDensity (fun x => ENNReal.ofReal ((r k).r x)) =
      volume.withDensity (fun x => ENNReal.ofReal ((s k).r x))) :
    volume.withDensity (fun x => ENNReal.ofReal ((density r).r x)) =
      volume.withDensity (fun x => ENNReal.ofReal ((density s).r x)) := by
  apply withDensity_congr_ae
  filter_upwards [ae_all_iff.mpr (fun k =>
    (withDensity_eq_iff_of_sigmaFinite (r k).measurable.ennreal_ofReal.aemeasurable
      (s k).measurable.ennreal_ofReal.aemeasurable).mp (h k))] with x hx
  exact congrArg ENNReal.ofReal (Finset.sum_congr (rfl : Finset.univ = (Finset.univ : Finset (Fin m))) fun k _ =>
    (ENNReal.ofReal_eq_ofReal_iff ((r k).nonneg x) ((s k).nonneg x)).mp (hx k))


def Simultaneous (F : Fin m → Point d → ℝ) :=
  (∀ k, Cube.Increasing (F k)) → ∀ s : ℝ → Shift (m*d),
    RationalLaw d (fun h => grid F h (s h)) (density (fun k => profile (F k)))

theorem rational_ae (H : Fin m → Point (n+2) → ℝ) (N : ℕ)
    (hs : ∀ k, ContDiff ℝ ∞ (H k)) :
    ∀ᵐ ξ ∂law m (n+2), Simultaneous (proposed H N ξ) := by
  classical
  let f := proposed H N
  let X := fun ξ => grid (f ξ)
  let good := fun ξ => ∀ k, Cube.Increasing (f ξ k)
  have he (ξ) (hp : good ξ) (k) :
      ∃ G : Principal (n+2) (Draw (n+2)), G.F =ᶠ[𝓝 (draw ξ k)] Cube.proposed (H k) N :=
    Cube.local_principal (Cube.smooth _ _ (hs k)) (Cube.joint _ _ (hs k)) (hp k)
  let r := fun ξ k => if h : good ξ then (he ξ h k).choose.profile (draw ξ k) else profile (f ξ k)
  have hr (ξ) (hp : good ξ) (k) :
      r ξ k = (he ξ hp k).choose.profile (draw ξ k) := dite_eq_left hp
  have hh (ξ) (hp : good ξ) (s : ℝ → Shift (m*(n+2))) (a b : ℝ) (hab : a < b) (p : Test) :
      SmallBlocks (Band.physical hab) (density (r ξ)) p (n+2)
        (fun h => (exposure H N h (s h)).realized ξ) := by
    simp_rw [realized]
    apply small
    intro k
    rw [hr ξ hp k]
    exact (Cube.data_local (H k) N _ (draw ξ k) (he ξ hp k).choose_spec
      (fun h => shift (s h) k)).smallBlocks hab p

  let G : ShiftedTests (law m (n+2)) n good X (fun ξ => density (r ξ)) :=
    ⟨exposure H N,2*(n+2),(m:ℝ)+1,3^(n+2),by positivity,by positivity,by omega,sizes H N,
      ae_of_all _ fun ξ hg => ⟨sample_rounds H N ξ hs,hh ξ hg⟩⟩
  filter_upwards [G.rational] with ξ hξ
  intro hp s
  apply (hξ hp s (boundedMass (f ξ) s)).same_projection
  apply projection_sum
  intro k
  rw [hr ξ hp k,← Cube.project (f := proposed H N ξ k) (Cube.smooth _ _ (hs k) _) (hp k)]
  exact ((he ξ hp k).choose.target (draw ξ k)).symm.trans
    (congrArg (Measure.map · (volume.restrict (core 0 1))) (he ξ hp k).choose_spec.eq_of_nhds)

end BerryTabor.Batch

