module

public import BerryTabor.SectorCharacterSpace
public import BerryTabor.ConcentrationPotentialAnnulus

@[expose] public section


/-! # A single prevalent family for all torsion translation groups and characters -/
noncomputable section
namespace BerryTabor.Sector
open MeasureTheory Set Filter Topology Matching Batch UnitAddTorus
open Rare.Box (Point Label site)
open scoped ContDiff ENNReal Classical

variable {d n N : ℕ} {a b h : ℝ}

open Toroidal.Angular.Potential

def zeroRule (d : ℕ) : Jet.Rule d where
  R _ _ _ := 0
  germ _ _ := rfl
  family _ _ _ := Cube.Family.constant contDiff_const

theorem plain_prevalent {O : Set (Point (n+2))} (ho : IsOpen O) :
    Prevalent (Cube.shiftOn O) (fun H =>
      (∀ᵐ x ∂volume.restrict O, Probe.Jets.Regular H.val x) ∧
        ∀ N : ℕ, [NeZero N] → Limit N O (fun _ => H.val)) := by
  obtain ⟨D,hD,hp,hk⟩ := prevalent (zeroRule _) ho
  refine ⟨D,hD,fun H hH => ⟨(hp H hH).1,fun N _ => ?_⟩,hk⟩
  have he : (zeroRule _).symbol H.val = fun _ => H.val := by
    funext h x
    simp [Jet.Rule.symbol,zeroRule]
  rw [← he]
  exact (hp H hH).2 N


/-- Each marginal limit uses the actual character space in Haar L² and
the uniform origin scaled by the reciprocal group order. -/
theorem annular_poisson (n : ℕ) :
    Prevalent (fun u v : Changes (n+2) => u+v) (fun u =>
      (∀ᵐ x ∂volume.restrict (annulus (n+2)), Probe.Jets.Regular (energy u).val x) ∧
        ∀ N : ℕ, [NeZero N] → ∀ a b, 1 < a → a < b → b < 4 →
        ∃ hv : sublevel (energy u).val a < sublevel (energy u).val b,
          ∀ (χ : AddChar (Group (n+2) N) ℂ) (θ : ℝ → Point (n+2)),
            (∃ Y, Levels χ (fun _ => (energy u).val) θ a b Y) ∧
            ∀ Y, Levels χ (fun _ => (energy u).val) θ a b Y →
              Tendsto (fun h => intervalLaw (fun x => weight (n+2) N * sublevel (energy u).val x)
                (mul_lt_mul_of_pos_left hv (weight_pos (n+2) N)) (Y h) (h^(n+2)))
              (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) := by
  obtain ⟨D,hD,hp,hk⟩ := pullback (plain_prevalent (annulus_open (n+2)))
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro N _ a b ha hab hb
  have V := window u ha hab hb
  have hh := ((elliptic u).sublevels b).subset (preimage_mono (Icc_subset_Iic_self (a := a)))
  exact character_limit ((hp u hu).2 N) hab.le
    (Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_Icc.preimage (energy u).smooth.continuous,hh⟩)
    V.positive (contained u ha hb) V.below hh (.of_forall fun _ => Subset.rfl)

end BerryTabor.Sector
