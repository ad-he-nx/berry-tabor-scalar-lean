module

public import BerryTabor.DivisionCenterBound

@[expose] public section


/-!
# Flatness on one action torus gives quantitative decay of the physical column

All derivatives below order 2N are evaluated on the fixed stationary
set. The estimate applies to every action family at distance O(h),
without requiring its derivative or a limiting displacement.
-/
noncomputable section
namespace BerryTabor.Canonical.Window.Column
open Set Filter Topology MeasureTheory Critical Stationary Division
open scoped ContDiff

variable {d N : ℕ} {q p : E d × E d → E d} {t : ℝ} {r : E d × E d}
    {G : Patch q p r t} {W : Window G} {x : E d} {I : ℝ → E d}

theorem flat_bound (C : W.Column)
    (hf : ∀ y : E d, (y,x) ∈ G.D → ∀ j < 2*N,
      iteratedFDeriv ℝ j C.a (0,q (G.z (y,x)),y,x) = 0)
    (hi : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖I h - x‖ ≤ K*h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖C.normalizedVector h (I h)‖ ≤ B*h^N := by
  obtain ⟨K,hK,hi⟩ := hi
  have hc : HasCompactSupport (reorder C.a) :=
    (C.compact.image encode_cont).of_isClosed_subset (isClosed_tsupport _) (reorder_support C.compact)
  have he : FlatCore G.S t x (2*N) (reorder C.a) := by
    intro u hg hu
    change Flat (2*N) (C.a ∘ decode) (0,u)
    have hd : ContDiff ℝ ∞ (decode (d := d)) := by unfold decode rearrange; fun_prop
    apply Flat.comp _ C.smooth hd
    by_cases h : decode (0,u) ∈ tsupport C.a
    · have hy : (rearrange u).2 ∈ G.D := W.enlarge.inside _ (C.inside h)
      have hr : (rearrange u).1 = q (G.z (rearrange u).2) :=
        stationary_position G.smooth G.pos.ne' rfl (G.good _ hy) hg
      let y := (rearrange u).2.1
      have hh : (rearrange u).2 = (y,x) := Prod.ext rfl hu
      change Flat (2*N) C.a (0,(rearrange u).1,(rearrange u).2)
      rw [hr,hh]
      exact hf y (hh ▸ hy)
    exact Flat.of_eventually (notMem_tsupport_iff_eventuallyEq.mp h)
  obtain ⟨B,hB,hb⟩ := emit_bound G.smooth G.pos (reorder_smooth C.smooth C.compact).smooth hc he hK hi
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with h hh
  have hv : C.normalizedVector h (I h) = emit G.smooth
      (reorder_smooth C.smooth C.compact).smooth hc t h (I h) := by
    apply Lp.ext
    filter_upwards [C.eval_ae h (I h),
      emit_ae G.smooth (reorder_smooth C.smooth C.compact).smooth hc t h (I h)] with y hy hv
    rw [hy,hv,state_reorder]
  rw [hv]
  exact hh

end BerryTabor.Canonical.Window.Column
