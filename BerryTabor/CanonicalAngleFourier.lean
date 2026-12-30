module

public import BerryTabor.CanonicalAngleChart

@[expose] public section


/-! # Exact Fourier representation of the local pairing -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

open Fiber

def rotate (a : Input m → ℂ) (u : Actions m) :=
  a (u.1.1,u.2,u.1.2.1,u.1.2.2)

theorem compact_rotate {a : Input m → ℂ} (ha : HasCompactSupport a) :
    HasCompactSupport (rotate a) := by
  let g (u : Input m) := ((u.1,u.2.2),u.2.1)
  apply HasCompactSupport.of_support_subset_isCompact
    (ha.image (show Continuous g by unfold g; fun_prop))
  exact fun u hu => ⟨_,subset_closure (show a (u.1.1,u.2,u.1.2.1,u.1.2.2) ≠ 0 from hu),rfl⟩

def angularIntegral (b : Actions m → ℂ) (h : ℝ) (I J : E m) :=
  ∫ θ, b ((h,I,J),θ) * Bilinear.oscillation h ⟪θ,J-I⟫

theorem angular (c : Fiber.Chart (averageAngle S)) (hs : ContDiff ℝ ∞ S)
    {a : Input m → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hi : tsupport (rotate a) ⊆ c.domain) :
    ∃ b : Actions m → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ h I J, pairedIntegral S a h I J = angularIntegral b h I J) ∧
      (∀ y, marker y ∈ c.domain → GeneratedAt q p t z S y →
        b ((0,y.2,y.2),(z y).1) =
          c.density ((0,y.2,y.2),(z y).1) • a (0,y.1,y.2,y.2)) := by

  have hr : ContDiff ℝ ∞ (rotate a) := ha.comp (by fun_prop)
  refine ⟨c.pull (rotate a),c.smooth_pull (compact_rotate hc) hi hr,
    c.compact_pull (compact_rotate hc) hi,?_,?_⟩
  · intro h I J
    simp only [pairedIntegral,action_difference hs h]
    exact c.change hi (h,I,J) (fun θ => Bilinear.oscillation h ⟪θ,J-I⟫)
  · intro y hy hg
    have hu : c.e (marker y) = ((0,y.2,y.2),(z y).1) := by
      rw [c.eqn,total,angle_first hg]
      rfl
    have hd : c.e (marker y) ∈ c.D := by
      obtain ⟨w,hw,he⟩ := hy
      rwa [← he,c.e.right_inv (c.target hw)]
    rw [← hu,Fiber.Chart.pull,indicator_of_mem hd,c.e.left_inv (c.subset_source hy)]
    rfl

end BerryTabor.Canonical

