module

public import BerryTabor.RarePhaseState

@[expose] public section


/-!
# Physical image of a single column

A local left symbol acts on a configuration state. The same
observation, sheared phase and auxiliary cutoff can be used
for the resulting column. Only the compact amplitude changes.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal
open Bilinear (split)

variable {d : ℕ} {S : Space d × Space d → ℝ} {a : Canonical.Input d → ℂ}
    {t : ℝ} {D : Set (Space d)} {Y : Type} {b : Left.Data d → ℂ}

namespace Observation

variable (R : Observation Y d)

theorem compose (hs : ContDiff ℝ ∞ S) (t : ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hR : R.Covers a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ c : Canonical.Input d → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      ∀ h : ℝ, 0 < h → ∀ ξ x,
        Left.action b h x (Canonical.state S t a h ξ) = R.cutState S t c h ξ x := by
  have hp := Canonical.smooth_phase hs t
  obtain ⟨c,hc',hcc,he,_⟩ := Left.compose hp ha hc hb hcb
  refine ⟨c,hc',hcc,fun h hh ξ x => ?_⟩
  have hh' : Left.action b h x (Canonical.state S t a h ξ) = Canonical.state S t c h ξ x := by
    rw [funext (Canonical.state_eq hs ha t h ξ),Canonical.state_eq hs hc' t h ξ,
      Left.interchange _ hp ha hc hb hcb]
    exact integral_congr_ae (Eventually.of_forall (he h hh x))
  rw [hh']
  apply integral_congr_ae
  filter_upwards with η
  by_cases hv : R.χ η = 1
  · rw [hv,one_mul]
  have hv' : Left.wave (Canonical.phase S t) a h (η,ξ) = 0 := by
    funext y
    have hz : a (h,y,η,ξ) = 0 := by_contra (fun hn => hv (hR _ _ _ _ hn))
    simp [Left.wave,hz]
  rw [← he h hh x (η,ξ),hv']
  simp [Left.action]

variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {θ : Offset d}
    {ops : Submodule ℂ (Polar.Map (Angular.Physical d) Y)}

def Reads (θ : Offset d) (T : Polar.Map (Angular.Physical d) Y)
    (state : ℝ → Space d → Space d → ℂ) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : lattice d, ∀ v,
    inner ℂ v (Polar.fourier T h (e () n)) =
      ∫ x, R.w h v x * state h (point θ h n) x

def piece (hs : ContDiff ℝ ∞ S) (t : ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (had : (R.patch hs t).Admits D θ ops)
    (T : Polar.Map (Angular.Physical d) Y) (ht : R.Reads θ T (R.cutState S t a)) :
    Piece D θ ops where
  C := R.patch hs t
  admissible := had
  a := put a
  supported := R.put_piece hs t ha hc
  T := T
  column := ht.mono fun h hh n v => (hh n v).trans (R.identity hs ha hc t h v _)

theorem pair (hs : ContDiff ℝ ∞ S) (t : ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hR : R.Covers a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (had : (R.patch hs t).Admits D θ ops)
    {A L : Polar.Map (Angular.Physical d) Y}
    (hA : R.Reads θ A (Canonical.state S t a))
    (hL : R.Reads θ L (fun h ξ x => Left.action b h x (Canonical.state S t a h ξ))) :
    ∃ U V : Piece D θ ops, U.T = A ∧ V.T = L := by
  have hA' : R.Reads θ A (R.cutState S t a) := by
    rw [show R.cutState S t a = Canonical.state S t a from
      funext fun h => funext (R.state hR S t h)]
    exact hA
  obtain ⟨c,hc',hcc,he⟩ := R.compose hs t ha hc hR hb hcb
  have hL' : R.Reads θ L (R.cutState S t c) := by
    filter_upwards [hL,self_mem_nhdsWithin] with h hh (hp : 0 < h)
    intro n v
    simpa only [he h hp] using hh n v
  exact ⟨R.piece hs t ha hc had A hA',R.piece hs t hc' hcc had L hL',rfl,rfl⟩

end Observation
end BerryTabor.PhaseShift
