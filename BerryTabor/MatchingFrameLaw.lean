module

public import BerryTabor.MatchingFrameProfile
public import BerryTabor.MatchingFrameLabels
public import BerryTabor.BatchLaw

@[expose] public section


/-!
# Local laws for the true physical lattices in disjoint cubes

The signs and shifts used in these formulas are determined by the
physical positions, and do not enter the probabilistic hypotheses.
-/

noncomputable section

namespace BerryTabor.Batch

open Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)
open Rare.Box.UnitGrid (profile)

variable {m d n : ℕ} {L : ℝ} {H : Point d → ℝ} (F : Fin m → Frame d)

theorem covered_volume (hL : 0 < L)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L)) :
    volume.real (⋃ i, core (F i).lo L) = (m:ℝ) * L^d := by
  rw [measureReal_iUnion_fintype (f := fun i => core (F i).lo L) hd
    (fun _ => measurableSet_Icc) (fun _ => (Rare.Box.core_finite _ _).ne)]
  simp [Rare.Box.core_volume _ hL.le]

theorem actions_weyl (H : Point d → ℝ) (hL : 0 < L)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L))
    (u : ℝ → Point d) :
    Weyl d (fun h => actions F L H h (u h)) (volume.real (⋃ i, core (F i).lo L)) := by
  rw [covered_volume F hL hd]
  exact physical_weyl (fun k => H ∘ (F k).chart L) hL (fun h => twists F L h (u h))

def actionsProfile (H : Point d → ℝ) (hL : 0 < L) :=
  (density (fun i => profile (H ∘ (F i).chart L))).rescale (L^d) (pow_nonneg hL.le d)

theorem actions_rational (hL : 0 < L) (hf : ContDiff ℝ ∞ H)
    (hp : ∀ i, ∀ x ∈ core (F i).lo L,
      if (F i).rev then partial₀ H x < 0 else 0 < partial₀ H x)
    (hs : Simultaneous (fun i => H ∘ (F i).chart L)) (u : ℝ → Point d) :
    RationalLaw d (fun h => actions F L H h (u h)) (actionsProfile F H hL) :=
  physical_rational (hs fun i => (F i).increasing hL hf (hp i))
    hL (fun h => twists F L h (u h))

theorem actions_projection {H : Point (n+2) → ℝ} (F : Fin m → Frame (n+2))
    (hL : 0 < L) (hf : ContDiff ℝ ∞ H)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L))
    (hp : ∀ i, ∀ x ∈ core (F i).lo L,
      if (F i).rev then partial₀ H x < 0 else 0 < partial₀ H x) :
    (volume.restrict (⋃ i, core (F i).lo L)).map H =
      volume.withDensity fun x => ENNReal.ofReal ((actionsProfile F H hL).r x) :=
  projection_regular F hL hf hd hp

end BerryTabor.Batch
