module

public import BerryTabor.CanonicalAuxPacket
public import BerryTabor.CanonicalAuxRank

@[expose] public section


/-! # Exact gain of one semiclassical order for every vanishing column -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

open Critical (axis gradient Base Param)
open Bilinear (split)
open Real (pi)


theorem stationary_position (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0)
    {u : Coords m} {x : E m} (hr : rearrange u = (x,y))
    (hg : GeneratedAt q p t z S y) (hu : gradient (exponent S t) u = 0) : x = q (z y) := by
  have he : t⁻¹ • (x-q (z y)) = 0 := by
    ext i
    have hh := congrFun hu i
    rw [gradient_formula hs,hr,hg.differential,hg.auxiliary_eq ht] at hh
    simp only [inner_zero_right,zero_add,add_zero,Critical.axis,
      EuclideanSpace.inner_basisFun_real,Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (inv_ne_zero ht))

theorem gain (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) {a : Input m → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hz : ∀ x y, a (0,x,y) ≠ 0 →
      GeneratedAt q p t z S y ∧ x ≠ q (z y)) :
    ∃ c : Input m → ℂ, ContDiff ℝ ∞ c ∧
      (∃ K : Set (Point m), IsCompact K ∧ ∀ u : Input m, u.2 ∉ K → c u = 0) ∧
      ∀ h : ℝ, 0 < h → ∀ J x, state S t a h J x = h * state S t c h J x := by

  have hz' : Critical.ZeroOnCritical (exponent S t) (reorder a) := by
    intro u hu
    by_contra hn
    obtain ⟨hg,hne⟩ := hz (rearrange u).1 (rearrange u).2 hn
    exact hne (stationary_position hs ht rfl hg hu)
  obtain ⟨b,hb,he⟩ := Critical.reduce (exponent_smooth hs t) isOpen_univ
    (exponent_regular hs ht) (reorder_smooth ha hc) hz'
  obtain ⟨hr,hk⟩ := recover_smooth hb
  refine ⟨recover b,hr,hk,fun h hh J x => ?_⟩
  rw [← state_reorder,he h hh,phaseIntegral_eq]

end BerryTabor.Canonical
