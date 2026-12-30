module

public import BerryTabor.RareJetData
public import BerryTabor.RareBatch
public import BerryTabor.JetLocal
public import BerryTabor.BatchExposure

@[expose] public section


/-!
# Products of independent coefficient blocks with local lower symbols

The physical energy and all shifts are fixed while the exposed vectors
are integrated. Every box may have its own rule. The projected densities
are summed before integrating over the common energy.
-/

open Filter MeasureTheory Finset
open scoped Topology ContDiff

noncomputable section

namespace BerryTabor.Jet
open Rare Probe
open Rare.Box (Point)
open Rare.Box.UnitGrid (Q I point active)
open Batch (shift combined_error)

variable {m d : ℕ}

private lemma tendsto_zero_sum {f : Fin m → ℝ → ℝ}
    (hf : ∀ k, Tendsto (f k) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun h => ∑ k, f k h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [sum_const_zero] using tendsto_finsetSum (f := f) (a := fun _ => 0)
    univ (fun k _ => hf k)

variable (T : Fin m → Rule d) (H : Fin m → Point d → ℝ) (N : ℕ)
    (hs : ∀ k, ContDiff ℝ ∞ (H k)) (ξ : Fin m → Draw d)

abbrev oneBox (h : ℝ) (u : Shift (m*d)) (k : Fin m) :=
  model (T k) (H k) N (hs k) (ξ k) h (shift u k)

/-- Frozen model with one independent vector per retained cube in each box. -/
abbrev batch_model (h : ℝ) (u : Shift (m*d)) : Rare.Model where
  I := I d h
  Q := Fin m × Q d h
  U _ := CoeffVector d
  law _ := vectorLaw d
  active q := active h (shift u q.1) q.2
  level q i := (oneBox T H N hs ξ h u q.1).level q.2 i
  measurable q i := (oneBox T H N hs ξ h u q.1).measurable q.2 i

variable (h : ℝ) (u : Shift (m*d)) (B : Band) (p : Test) (ε : ℝ)

private lemma one_mass (e : ℝ) (k : Fin m) (q : Q d h) :
    mass ((batch_model T H N hs ξ h u).experiment B p ε).P ((batch_model T H N hs ξ h u).experiment B p ε).g e (k,q) =
      mass ((oneBox T H N hs ξ h u k).experiment B p ε).P
        ((oneBox T H N hs ξ h u k).experiment B p ε).g e q := by
  erw [(batch_model T H N hs ξ h u).mass_eq, (oneBox T H N hs ξ h u k).mass_eq]
  rfl

private lemma total_mass (e : ℝ) :
    (∑ q, mass ((batch_model T H N hs ξ h u).experiment B p ε).P
      ((batch_model T H N hs ξ h u).experiment B p ε).g e q) =
      ∑ k, ∑ q, mass ((oneBox T H N hs ξ h u k).experiment B p ε).P
        ((oneBox T H N hs ξ h u k).experiment B p ε).g e q := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun k _ => sum_congr rfl fun q _ => one_mass T H N hs ξ h u B p ε e k q

private lemma total_pairs :
    ((batch_model T H N hs ξ h u).experiment B p ε).pairError B.μ =
      ∑ k, ((oneBox T H N hs ξ h u k).experiment B p ε).pairError B.μ := by
  simp_rw [Experiment.pairError_eq]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => sum_congr rfl fun q _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => ?_
  erw [(batch_model T H N hs ξ h u).collision_eq, (oneBox T H N hs ξ h u k).collision_eq]
  rfl

/-- The superposition uses all boxes at the very same energy and scale. -/
theorem small (s : ℝ → Shift (m*d)) {B : Band} {r : Fin m → Profile} {p : Test}
    (hsmall : ∀ k, SmallBlocks B (r k) p d
      (fun h => model (T k) (H k) N (hs k) (ξ k) h (shift (s h) k))) :
    SmallBlocks B (Batch.density r) p d (fun h => batch_model T H N hs ξ h (s h)) := by
  constructor
  · have hh := tendsto_zero_sum (fun k => (hsmall k).pair)
    exact hh.congr' (Eventually.of_forall fun h => (total_pairs T H N hs ξ h (s h) B p (h^d)).symm)
  · have hh := tendsto_zero_sum (fun k => (hsmall k).first)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun h => Experiment.massError_nonneg _ _ _) ?_
    intro h
    exact combined_error (fun k => (oneBox T H N hs ξ h (s h) k).experiment B p (h^d))
      ((batch_model T H N hs ξ h (s h)).experiment B p (h^d)) B r p
      (total_mass T H N hs ξ h (s h) B p (h^d))
  · choose b hb hu using fun k => (hsmall k).small
    refine ⟨fun h => ∑ k, b k h, tendsto_zero_sum hb, ?_⟩
    filter_upwards [eventually_all.mpr hu] with h hh
    have hn (k : Fin m) (_ : k ∈ univ) := (hh k).1
    refine ⟨sum_nonneg hn, ?_⟩
    rintro e ⟨k,q⟩
    exact (one_mass T H N hs ξ h (s h) B p (h^d) e k q).le.trans
      (((hh k).2 e q).trans (single_le_sum hn (mem_univ k)))

open Batch (Outside Ω law bg block split_preserves slice draw kept)
variable {h : ℝ}

def batchExposure (h : ℝ) (u : Shift (m*d)) : Exposure (law m d) where
  A := Outside m d h
  bg := bg m d h
  Q := Fin m × Q d h
  U _ := CoeffVector d
  law _ := vectorLaw d
  split := Batch.split h
  preserving := split_preserves m d h
  I := I d h
  active _ q := active h (shift u q.1) q.2
  activeMeas := by
    intro q i
    by_cases hi : i ∈ active h (shift u q.1) q.2 <;> simp [hi]
  level z q i := eval (T q.1) (H q.1) N (slice z q.1) q.2 (point h (shift u q.1) i)
  levelMeas := by
    intro q i
    have hz : Measurable fun z : Outside m d h => slice z q.1 :=
      Measurable.of_eval fun i => measurable_pi_apply
        (⟨(q.1,i.val),fun he => i.property (Finset.mem_product.mp he).2⟩ :
          ↥((block m d h : Set (Batch.Keys m d))ᶜ))
    have hj : Measurable fun w : Outside m d h × CoeffVector d => (slice w.1 q.1,w.2) :=
      (hz.comp measurable_fst).prodMk measurable_snd
    have hh := (measurable_eval (T q.1) (H q.1) N (hs q.1) q.2 (point h (shift u q.1) i)).comp hj
    exact hh

lemma realized (ζ : Ω m d) (h : ℝ) (u : Shift (m*d)) :
    (batchExposure T H N hs h u).realized ζ = batch_model T H N hs (draw ζ) h u := rfl

lemma sample (r : Rare.Box.UnitGrid.Ready h) (ζ : Ω m d) (u : Shift (m*d)) :
    (batchExposure T H N hs h u).sample ζ =
      kept (fun k => (T k).symbol (Cube.proposed (H k) N (draw ζ k)) h) h u := by
  let L := Σ q : Fin m × Q d h, { i // i ∈ active h (shift u q.1) q.2 }
  have he : (fun x : L =>
      level (T x.1.1) (H x.1.1) N (draw ζ x.1.1) h x.1.2
        (point h (shift u x.1.1) x.2.val) (ζ (x.1.1,x.1.2.val))) =
      (fun x : L => (T x.1.1).symbol (Cube.proposed (H x.1.1) N (draw ζ x.1.1)) h
        (point h (shift u x.1.1) x.2.val)) := by
    funext x
    exact (at_site (T x.1.1) (H x.1.1) N r (draw ζ x.1.1) x.1.2
      (Rare.Box.UnitGrid.mem_active.mp x.2.property)).symm
  exact congrArg (fun f => Spectrum.mk L inferInstance f) he

theorem sizes : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u,
    (batchExposure T H N hs h u).Sizes (dyadicScale h) (2*d) ((m:ℝ)+1) (3^d) (h^d) :=
  Batch.sizes H N

end BerryTabor.Jet
