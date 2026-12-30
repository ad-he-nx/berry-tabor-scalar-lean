module

public import BerryTabor.RarePhasePhysical
public import BerryTabor.RarePhaseBranch

@[expose] public section


/-!
# The original graph integral tested against an incoming character

The action and angle variables in the original oscillatory integral
are integrated first. The exact reduction gives a compact smooth
amplitude on the sheared phase. The first transport identity and
the two graph pieces then follow from the physical left symbol.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal

variable {d : ℕ} {S : Space d × Space d → ℝ} {a : Canonical.Column d}
    {t : ℝ} {D : Set (Space d)} {Y : Type} {b : Left.Data d → ℂ}

def emitted (S : Space d × Space d → ℝ) (t : ℝ) (a : Canonical.Column d)
    (h : ℝ) (ξ x : Space d) :=
  ∫ η, Canonical.column S t a h (x,η,ξ)

theorem emission (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (t : ℝ) :
    ∃ c : Canonical.Input d → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      (∀ h : ℝ, 0 < h → emitted S t a h = Canonical.state S t c h) ∧
      ∀ p, c p ≠ 0 → ∃ y, a (p,y) ≠ 0 := by
  let hf : ContDiff ℝ ∞ (Canonical.incident S) :=
    (Canonical.translated_smooth hs).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  let τ := ContinuousLinearMap.fst ℝ ℝ (Canonical.Point d)
  refine ⟨Bilinear.symbol hf hc ha τ,Bilinear.smooth_symbol hf hc ha τ,
    Bilinear.compact_symbol hf hc ha τ,?_,?_⟩
  · intro h hh
    funext ξ x
    apply integral_congr_ae
    filter_upwards with η
    rw [Canonical.column,Canonical.plane_eq,Left.wave,Bilinear.exact_symbol hf hc ha τ _ hh,mul_comm]
    rfl
  · intro p hp
    by_contra! h
    exact hp (Bilinear.supported hf hc ha τ p h)

variable {q p : Space d × Space d → Space d} {r : Space d × Space d}
    (F : Canonical.Patch q p r t)

theorem transport (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hi : ∀ x y v, a ((0,x,y),v) ≠ 0 → y ∈ F.D)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    {H : Space d → ℝ} (hH : ContDiff ℝ ∞ H)
    (he : ∀ y ∈ F.D, b (0,q (F.z y),p (F.z y)) = H y.2) :
    ∃ c : Canonical.Input d → ℂ, ContDiff ℝ ∞ c ∧
      (∃ K : Set (Canonical.Point d), IsCompact K ∧
        ∀ u : Canonical.Input d, u.2 ∉ K → c u = 0) ∧
      ∀ h : ℝ, 0 < h → ∀ ξ x,
        Left.action b h x (emitted F.S t a h ξ) - (H ξ : ℂ) * emitted F.S t a h ξ x =
          h * Canonical.state F.S t c h ξ x := by
  obtain ⟨u,hu,huc,heq,hs⟩ := emission F.smooth ha hc t
  have hh (x y) (hn : u (0,x,y) ≠ 0) : y ∈ F.D := by
    obtain ⟨v,hv⟩ := hs _ hn
    exact hi x y v hv
  obtain ⟨c,hc',hcc,he'⟩ := F.transport hu huc hh hb hcb hH he
  exact ⟨c,hc',hcc,fun h hh ξ x => by rw [heq h hh,he' h hh]⟩

namespace Observation

variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {θ : Offset d}
    {ops : Submodule ℂ (Polar.Map (Angular.Physical d) Y)} (R : Observation Y d)

theorem emitted_pair (hs : ContDiff ℝ ∞ S) (t : ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hR : ∀ h x η ξ u, a ((h,x,η,ξ),u) ≠ 0 → R.χ η = 1)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (had : (R.patch hs t).Admits D θ ops)
    {A L : Polar.Map (Angular.Physical d) Y}
    (hA : R.Reads θ A (emitted S t a))
    (hL : R.Reads θ L (fun h ξ x => Left.action b h x (emitted S t a h ξ))) :
    ∃ U V : Piece D θ ops, U.T = A ∧ V.T = L := by
  obtain ⟨c,hc',hcc,heq,hs'⟩ := emission hs ha hc t
  have hv : R.Covers c := by
    intro h x η ξ hn
    obtain ⟨u,hu⟩ := hs' _ hn
    exact hR _ _ _ _ u hu
  refine R.pair hs t hc' hcc hv hb hcb had ?_ ?_
  · filter_upwards [hA,self_mem_nhdsWithin] with h hh (hp : 0 < h)
    simpa only [heq h hp] using hh
  · filter_upwards [hL,self_mem_nhdsWithin] with h hh (hp : 0 < h)
    simpa only [heq h hp] using hh

end Observation
end BerryTabor.PhaseShift
