module

public import BerryTabor.Batch

@[expose] public section


/-!
# Superposition of independent exposed families at a common energy

Several boxes use the same energy origin. We add the conditional intensities
before averaging over the energy. Only pairs from a single exposed cube
enter the ordered-pair error, so no independence of the frozen backgrounds
of the different boxes is required.
-/

open Filter MeasureTheory Finset
open scoped Topology

noncomputable section

namespace BerryTabor.Batch
open Rare Probe
open Rare.Box (Point)
open Rare.Box.UnitGrid (Q I point active)

variable {m d : ℕ}

lemma target_sum (r : Fin m → Profile) (p : Test) (e : ℝ) :
    (density r).target p e = ∑ k, (r k).target p e := by
  simp only [Profile.target, density, mul_sum]

private lemma tendsto_zero_sum {f : Fin m → ℝ → ℝ}
    (hf : ∀ k, Tendsto (f k) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun h => ∑ k, f k h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [sum_const_zero] using tendsto_finsetSum (f := f) (a := fun _ => 0)
    univ (fun k _ => hf k)

lemma combined_error (X : Fin m → Experiment ℝ) (Y : Experiment ℝ)
    (B : Band) (r : Fin m → Profile) (p : Test)
    (hs : ∀ e, (∑ q, mass Y.P Y.g e q) =
      ∑ k, ∑ q, mass (X k).P (X k).g e q) :
    Y.massError B.μ ((density r).target p) ≤
      ∑ k, (X k).massError B.μ ((r k).target p) := by
  have hi (k : Fin m) : Integrable (fun e =>
      |(∑ q, mass (X k).P (X k).g e q) - (r k).target p e|) B.μ :=
    ((X k).total_integrable B.μ |>.sub ((r k).target_integrable p _)).abs
  unfold Experiment.massError
  rw [← integral_finsetSum _ (fun k _ => hi k)]
  refine integral_mono ((Y.total_integrable B.μ).sub
    ((density r).target_integrable p B.μ)).abs (integrable_finsetSum _ (fun k _ => hi k)) ?_
  intro e
  dsimp only
  rw [hs, target_sum, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

variable (H : Fin m → Point d → ℝ) (N : ℕ) (ξ : Fin m → Draw d)

abbrev oneBox (h : ℝ) (u : Shift (m*d)) (k : Fin m) :=
  (Cube.exposure (H k) N h (shift u k)).realized (ξ k)

/-- Frozen model with one independent vector per retained cube in each box. -/
abbrev model (h : ℝ) (u : Shift (m*d)) : Rare.Model where
  I := I d h
  Q := Fin m × Q d h
  U _ := CoeffVector d
  law _ := vectorLaw d
  active q := active h (shift u q.1) q.2
  level q i := (oneBox H N ξ h u q.1).level q.2 i
  measurable q i := (oneBox H N ξ h u q.1).measurable q.2 i

variable (h : ℝ) (u : Shift (m*d)) (B : Band) (p : Test) (ε : ℝ)

private lemma one_mass (e : ℝ) (k : Fin m) (q : Q d h) :
    mass ((model H N ξ h u).experiment B p ε).P ((model H N ξ h u).experiment B p ε).g e (k,q) =
      mass ((oneBox H N ξ h u k).experiment B p ε).P
        ((oneBox H N ξ h u k).experiment B p ε).g e q := by
  erw [(model H N ξ h u).mass_eq, (oneBox H N ξ h u k).mass_eq]
  rfl

private lemma total_mass (e : ℝ) :
    (∑ q, mass ((model H N ξ h u).experiment B p ε).P
      ((model H N ξ h u).experiment B p ε).g e q) =
      ∑ k, ∑ q, mass ((oneBox H N ξ h u k).experiment B p ε).P
        ((oneBox H N ξ h u k).experiment B p ε).g e q := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun k _ => sum_congr rfl fun q _ => one_mass H N ξ h u B p ε e k q

private lemma total_pairs :
    ((model H N ξ h u).experiment B p ε).pairError B.μ =
      ∑ k, ((oneBox H N ξ h u k).experiment B p ε).pairError B.μ := by
  simp_rw [Experiment.pairError_eq]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => sum_congr rfl fun q _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => ?_
  erw [(model H N ξ h u).collision_eq, (oneBox H N ξ h u k).collision_eq]
  rfl

/-- The superposition uses all boxes at the very same energy and scale. -/
theorem small_varying (H : ℝ → Fin m → Point d → ℝ) (s : ℝ → Shift (m*d)) {B : Band} {r : Fin m → Profile} {p : Test}
    (hs : ∀ k, SmallBlocks B (r k) p d
      (fun h => (Cube.exposure (H h k) N h (shift (s h) k)).realized (ξ k))) :
    SmallBlocks B (density r) p d (fun h => model (H h) N ξ h (s h)) := by
  constructor
  · have hh := tendsto_zero_sum (fun k => (hs k).pair)
    exact hh.congr' (Eventually.of_forall fun h => (total_pairs (H h) N ξ h (s h) B p (h^d)).symm)
  · have hh := tendsto_zero_sum (fun k => (hs k).first)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun h => Experiment.massError_nonneg _ _ _) ?_
    intro h
    exact combined_error (fun k => (oneBox (H h) N ξ h (s h) k).experiment B p (h^d))
      ((model (H h) N ξ h (s h)).experiment B p (h^d)) B r p
      (total_mass (H h) N ξ h (s h) B p (h^d))
  · choose b hb hu using fun k => (hs k).small
    refine ⟨fun h => ∑ k, b k h, tendsto_zero_sum hb, ?_⟩
    filter_upwards [eventually_all.mpr hu] with h hh
    have hn (k : Fin m) (_ : k ∈ univ) := (hh k).1
    refine ⟨sum_nonneg hn, ?_⟩
    rintro e ⟨k,q⟩
    exact (one_mass (H h) N ξ h (s h) B p (h^d) e k q).le.trans
      (((hh k).2 e q).trans (single_le_sum hn (mem_univ k)))

theorem small (s : ℝ → Shift (m*d)) {B : Band} {r : Fin m → Profile} {p : Test}
    (hs : ∀ k, SmallBlocks B (r k) p d
      (fun h => (Cube.exposure (H k) N h (shift (s h) k)).realized (ξ k))) :
    SmallBlocks B (density r) p d (fun h => model H N ξ h (s h)) := by
  exact small_varying N ξ (fun _ => H) s hs

theorem limit (s : ℝ → Shift (m*d)) {B : Band} {r : Fin m → Profile} {p : Test}
    (hs : ∀ k, SmallBlocks B (r k) p d
      (fun h => (Cube.exposure (H k) N h (shift (s h) k)).realized (ξ k))) :
    Tendsto (conditionalAverage B p d (fun h => model H N ξ h (s h)))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ e, (density r).laplace p e ∂B.μ)) :=
  (small H N ξ s hs).limit

end BerryTabor.Batch
