module

public import BerryTabor.MovingGrid
public import BerryTabor.RareVarying

@[expose] public section


/-! # The finite-box law for symbols varying smoothly with the semiclassical parameter -/
noncomputable section
namespace BerryTabor.Batch.Moving
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Rare.Box.UnitGrid (profile)

variable {m d n : ℕ}

def Simultaneous (F : ℝ → Fin m → Point d → ℝ) :=
  (∀ k, Cube.Increasing (F 0 k)) → ∀ s : ℝ → Shift (m*d),
    RationalLaw d (fun h => grid F h (s h)) (density (fun k => profile (F 0 k)))

def proposed (F : ℝ → Fin m → Point d → ℝ) (N : ℕ) (ξ : Ω m d) (h : ℝ) :=
  Batch.proposed (F h) N ξ

theorem smooth {F : ℝ → Fin m → Point d → ℝ} (hf : Smooth F) (N : ℕ) (ξ : Ω m d) :
    Smooth (proposed F N ξ) :=
  fun i => (hf i).add (((Cube.atlas d).probe N (draw ξ i)).smooth.comp contDiff_snd)

def expose (F : ℝ → Fin m → Point d → ℝ) (N : ℕ) (h : ℝ) :=
  Batch.exposure (F h) N h

theorem sample_rounds {F : ℝ → Fin m → Point d → ℝ} (hf : Smooth F) (N : ℕ) (ξ : Ω m d) :
    RoundsTo d (grid (proposed F N ξ)) (fun h u => (expose F N h u).sample ξ) := by
  obtain ⟨M,K,hM,he⟩ := rounds (smooth hf N ξ)
  refine ⟨M,K,hM,fun η hη => ?_⟩
  filter_upwards [he η hη,(meshPoint_tendsto d).eventually
    Rare.Box.UnitGrid.eventually_ready] with h hh hr
  intro u
  unfold expose
  rw [Batch.sample _ _ hr ξ]
  exact hh u


theorem sizes (F : ℝ → Fin m → Point d → ℝ) (N : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, (expose F N h u).Sizes (dyadicScale h)
      (2*d) ((m:ℝ)+1) (3^d) (h^d) := by
  filter_upwards [Rare.Box.UnitGrid.eventually_ready] with h r
  intro u
  constructor
  · change (Fintype.card (Fin m × Rare.Box.UnitGrid.Q d h) : ℝ) ≤ _
    rw [Fintype.card_prod,Fintype.card_fin,Rare.Box.UnitGrid.count d r.pos,
      Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact ae_of_all _ (fun _ q => Rare.Box.UnitGrid.active_mass r (shift u q.1) q.2)

theorem rational_ae (F : ℝ → Fin m → Point (n+2) → ℝ) (N : ℕ) (hs : Smooth F) :
    ∀ᵐ ξ ∂law m (n+2), Simultaneous (proposed F N ξ) := by
  classical
  let f := proposed F N
  let X := fun ξ => grid (f ξ)
  let good := fun ξ => ∀ k, Cube.Increasing (f ξ 0 k)
  have he (ξ) (hp : good ξ) (k) :=
    Cube.varying_data (fun h => F h k) N (hs k) (draw ξ k) (hp k)
  let r := fun ξ k => if h : good ξ then (he ξ h k).choose else profile (f ξ 0 k)
  have hr (ξ) (hp : good ξ) (k) : r ξ k = (he ξ hp k).choose := dite_eq_left hp
  have hh (ξ) (hp : good ξ) (s : ℝ → Shift (m*(n+2))) (a b : ℝ) (hab : a < b) (p : Test) :
      SmallBlocks (Band.physical hab) (density (r ξ)) p (n+2)
        (fun h => (expose F N h (s h)).realized ξ) := by
    unfold expose
    simp_rw [Batch.realized]
    apply small_varying
    intro k
    rw [hr ξ hp k]
    exact ((he ξ hp k).choose_spec.2 (fun h => shift (s h) k)).some.smallBlocks hab p

  let G : ShiftedTests (law m (n+2)) n good X (fun ξ => density (r ξ)) :=
    ⟨expose F N,2*(n+2),(m:ℝ)+1,3^(n+2),by positivity,by positivity,by omega,sizes F N,
      ae_of_all _ fun ξ hg => ⟨sample_rounds hs N ξ,hh ξ hg⟩⟩
  filter_upwards [G.rational] with ξ hξ
  intro hp s
  apply (hξ hp s (boundedMass (f ξ) s)).same_projection
  apply projection_sum
  intro k
  rw [hr ξ hp k,← Cube.project (f := proposed F N ξ 0 k) ((smooth hs N ξ).each 0 k) (hp k)]
  exact (he ξ hp k).choose_spec.1.symm

end BerryTabor.Batch.Moving

