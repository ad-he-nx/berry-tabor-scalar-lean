module

public import BerryTabor.RarePhasePlane
public import BerryTabor.CanonicalTransport

@[expose] public section


/-!
# From a configuration-space state to a weak graph column

The integration in the sheared coordinate is carried out with a
fixed cutoff equal to one on the incoming amplitude support. This
cutoff can be retained when applying the physical left symbol.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal
open Nonstationary (Variables)
open Bilinear (split split_volume)

variable {d : ℕ} {S : Space d × Space d → ℝ} {a : Canonical.Input d → ℂ}
    {t : ℝ} {D : Set (Space d)} {Y : Type}

structure Observation (Y : Type) (d : ℕ) where
  w : ℝ → Y → Space d → ℂ
  good : ∀ h v, Integrable (w h v)
  χ : Space d → ℂ
  aux : Integrable χ

namespace Observation

variable (R : Observation Y d)

def weight (h : ℝ) (v : Y) (r : Variables (d+d)) :=
  R.w h v (split d r).1 * R.χ (split d r).2

theorem integrable (h : ℝ) (v : Y) : Integrable (R.weight h v) :=
  ((split_volume d).integrable_comp_emb (split d).toHomeomorph.measurableEmbedding).mpr
    ((R.good h v).mul_prod R.aux)

def cutState (S : Space d × Space d → ℝ) (t : ℝ)
    (a : Canonical.Input d → ℂ) (h : ℝ) (ξ x : Space d) :=
  ∫ η, R.χ η * Left.wave (Canonical.phase S t) a h (η,ξ) x

def put (a : Canonical.Input d → ℂ) : Arg (Variables (d+d)) d → ℂ :=
  a ∘ (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (unpack (split d))

def patch (hs : ContDiff ℝ ∞ S) (t : ℝ) : Patch Y d :=
  planePatch (split d) hs t univ R.integrable

theorem put_smooth (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (put a) :=
  ha.comp ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (unpack (split d))).contDiff

theorem put_compact (hc : HasCompactSupport a) : HasCompactSupport (put a) :=
  hc.comp_homeomorph ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (unpack (split d))).toHomeomorph

theorem put_piece (hs : ContDiff ℝ ∞ S) (t : ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    (R.patch hs t).CompactPiece (put a) := by
  let f (z : Arg (Variables (d+d)) d) := z.2.1
  refine ⟨put_smooth ha,put_compact hc,_,subset_univ _,
    (put_compact hc).image (show Continuous f by unfold f; fun_prop),?_⟩
  exact fun p hp => image_eq_zero_of_notMem_tsupport (fun h => hp ⟨p,h,rfl⟩)

theorem identity (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (t h : ℝ) (v : Y) (ξ : Space d) :
    (∫ x, R.w h v x * R.cutState S t a h ξ x) =
      ∫ r, R.weight h v r * kernel (columnPhase (split d) S t) (put a) h ξ r := by
  let g (u : Space d × Space d) := R.w h v u.1 * R.χ u.2 *
    Left.wave (Canonical.phase S t) a h (u.2,ξ) u.1
  have he (r : Variables (d+d)) : g (split d r) =
      R.weight h v r * kernel (columnPhase (split d) S t) (put a) h ξ r := by
    rw [kernel,columnPhase,phase_unit,mul_comm (Bilinear.oscillation _ _)]
    rfl
  have hi : Integrable g := by
    rw [← (split_volume d).integrable_comp_emb (split d).toHomeomorph.measurableEmbedding]
    simp only [Function.comp_def,he]
    exact (R.patch hs t).integrable_kernel (put_smooth ha) (put_compact hc) h v ξ
  simp_rw [← he]
  rw [(split_volume d).integral_comp (split d).toHomeomorph.measurableEmbedding g]
  rw [show (volume : Measure (Space d × Space d)) = volume.prod volume from rfl,
    integral_prod g hi]
  simp only [g,cutState,mul_assoc,integral_const_mul]

def Covers (a : Canonical.Input d → ℂ) : Prop :=
  ∀ h x η ξ, a (h,x,η,ξ) ≠ 0 → R.χ η = 1

theorem state (hR : R.Covers a) (S : Space d × Space d → ℝ) (t h : ℝ)
    (ξ : Space d) : R.cutState S t a h ξ = Canonical.state S t a h ξ := by
  funext x
  apply integral_congr_ae
  filter_upwards with η
  by_cases hn : a (h,x,η,ξ) = 0
  · simp [Left.wave,hn]
  rw [hR h x η ξ hn,one_mul]

end Observation
end BerryTabor.PhaseShift
