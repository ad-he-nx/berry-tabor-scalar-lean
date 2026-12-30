module

public import BerryTabor.SelectionInstance
public import BerryTabor.RarePhase

@[expose] public section


/-! # Regular finite selections in a single action chart -/
noncomputable section
namespace BerryTabor.Toroidal
open MeasureTheory Set Probe Filter Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {n d : ℕ} {a b : ℝ} {V : PhaseBand} {U : Set (Point d)} {f : Point d → ℝ}

def domains (U : Set (Point d)) (j : ℕ) := if j = 0 then U else ∅

theorem projects (P : PhaseWindow volume f a b) (hu : f ⁻¹' Icc a b ⊆ U) :
    P.band.Projects (domains U) (fun _ => f) := by
  intro s hs
  rw [P.volume_eq hs,tsum_eq_single 0 (fun j hj => by simp [domains,hj])]
  simp only [domains,ite_true]
  rw [inter_eq_self_of_subset_right (show f ⁻¹' (s ∩ Icc P.band.a P.band.b) ⊆ U from
    (preimage_mono inter_subset_right).trans hu)]
  rfl

theorem regular_domains (hr : ∀ᵐ x ∂volume.restrict U, Jets.Regular f x) :
    ∀ j, ∀ᵐ x ∂volume.restrict (domains U j), Jets.Regular f x := by
  intro j
  by_cases h : j = 0
  · simpa only [domains,h,ite_true] using hr
  · simp [domains,h]

abbrev Boxes (V : PhaseBand) (U : Set (Point (n+2))) (f : Point (n+2) → ℝ) :=
  Selection V (domains U) (fun _ => f)

namespace Boxes
variable {U : Set (Point (n+2))} {f : Point (n+2) → ℝ} (B : Boxes V U f)

theorem index (i : Fin B.m) : B.κ i = 0 := by
  have hp := B.length_pos
  have h : (B.F i).lo ∈ core (B.F i).lo B.L :=
    ⟨le_rfl,fun _ => le_add_of_nonneg_right hp.le⟩
  have hi := (B.sub i h).1
  by_contra hn
  simp [domains,hn] at hi

theorem subset (i : Fin B.m) : core (B.F i).lo B.L ⊆ U := by
  have h : core (B.F i).lo B.L ⊆ domains U (B.κ i) := (B.sub i).trans inter_subset_left
  simpa only [B.index,domains,ite_true] using h

theorem disjoint :
    Pairwise fun i k => Disjoint (core (B.F i).lo B.L) (core (B.F k).lo B.L) :=
  fun i k h => B.sep h ((B.index i).trans (B.index k).symm)

theorem global (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ G : B.Geometry, G.g = (fun _ => f ∘ coord (n+2)) ∧
      G.charts.ω = (fun _ => Jets.gradient f) := by
  obtain ⟨D,M,C,hD,hM,_,p,hp,he⟩ := Jets.charts (coord (n+2)) volume B.F
    (f := fun _ => f) B.patch
  obtain ⟨c,hc',q,hq,hω⟩ := p.replace_frequency
    (g := fun _ => Jets.gradient f) (fun _ => Jets.gradient_lipschitz hs hc) he
  refine ⟨⟨D,M,c,hD,hM,hc',q,fun i => ?_,fun _ => f ∘ coord (n+2),
    fun _ => hs.comp (coord _).contDiff,fun _ => hc.comp_homeomorph (coord _).toHomeomorph,
    fun _ _ _ => .rfl,?_⟩,rfl,hω⟩
  · rw [hq]; exact hp i
  · intro i x k
    rw [hω]
    exact Jets.divisor_eq hs x k

end Boxes
end BerryTabor.Toroidal
