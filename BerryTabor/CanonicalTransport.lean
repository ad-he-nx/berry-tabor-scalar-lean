module

public import BerryTabor.CanonicalAuxGain
public import BerryTabor.CanonicalRemainder

@[expose] public section


/-! # The first transport identity for a local graph quantization

The symbol b may depend on h. Only its restriction at h = 0 to the
canonical graph enters the hypothesis. The error is exactly h times
another oscillatory integral with a smooth amplitude and a uniform
compact set of spatial and auxiliary variables.
-/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}


variable {r : E m × E m} (F : Patch q p r t)

theorem Patch.transport {a : Input m → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hi : ∀ x y, a (0,x,y) ≠ 0 → y ∈ F.D)
    {b : Left.Data m → ℂ} (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    {H : E m → ℝ} (hH : ContDiff ℝ ∞ H)
    (he : ∀ y ∈ F.D, b (0,q (F.z y),p (F.z y)) = H y.2) :
    ∃ c : Input m → ℂ, ContDiff ℝ ∞ c ∧
      (∃ K : Set (Point m), IsCompact K ∧ ∀ u : Input m, u.2 ∉ K → c u = 0) ∧
      ∀ h : ℝ, 0 < h → ∀ J x,
        Left.action b h x (state F.S t a h J) - (H J : ℂ) * state F.S t a h J x =
          h * state F.S t c h J x := by

  obtain ⟨d,hd,hcd,hf,hg⟩ := state_compose F.smooth ha hca hb hcb t
  have hz (x : E m) (y : E m × E m) (hy : remainder H a d (0,x,y) ≠ 0) :
      GeneratedAt q p t F.z F.S y ∧ x ≠ q (F.z y) := by
    have hu : y ∈ F.D := hi x y (fun h => hy (by simp [remainder,hg,h]))
    have hh := F.good y hu
    refine ⟨hh,fun hx => hy ?_⟩
    have hp : momentum t (q (F.z y),y) = p (F.z y) := by
      have hm := hh.auxiliary_eq F.pos.ne' (q (F.z y))
      rw [sub_self,smul_zero] at hm
      exact (sub_eq_zero.mp hm).symm
    subst x
    simp only [remainder,hg,hp,he y hu,sub_self]
  obtain ⟨c,hc,hcc,he'⟩ := Canonical.gain F.smooth F.pos.ne' (remainder_smooth ha hd hH)
    (remainder_compact hca hcd H) hz
  refine ⟨c,hc,hcc,fun h hh J x => ?_⟩
  rw [hf h hh,← state_remainder F.smooth ha hca hd hcd,he' h hh]

end BerryTabor.Canonical

