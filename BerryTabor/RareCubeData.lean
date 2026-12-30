module

public import BerryTabor.RareRedraw
public import BerryTabor.CubeExposure
public import BerryTabor.ConcentrationUnitVolume

@[expose] public section


/-!
# The unit cube exposure is the clipped principal tiling

Every dyadic redraw recomputes the continuous principal level on the
full unit cube. Its local restrictions are exactly the independent
block formulas, including the prescribed arbitrary lattice shift.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace BerryTabor.Cube
open Rare.Box Probe
open Rare.Box.UnitGrid (Q I point active Ready lo side Valid principalTiling)

variable {n : ℕ} (H : Point (n+2) → ℝ) (N : ℕ) (G : Principal (n+2) (Draw (n+2)))
    (ξ : Draw (n+2))
    {h : ℝ} (t : Valid (weight (n+2) N) G.D h) (u : Shift (n+2))

def frozenDraw (h : ℝ) (ξ : Draw (n+2)) : Draw (n+2) :=
  freeze (selected (n+2) {0} (dyadicScale h)) (rest _ ξ)

abbrev tiling := principalTiling G (weight_pos (n+2) N) (frozenDraw h ξ) t u

/-- All points obtained by redrawing any one late block belong to any
given neighborhood of the original draw, uniformly over the replacement. -/
lemma redraw_eventually {k : ℕ} (ζ : Draw k) {p : Draw k → Prop} (hp : ∀ᶠ z in 𝓝 ζ, p z) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v, p (redraw h ζ v) := by
  classical
  let V (h : ℝ) : Choices k h :=
    if e : ∃ v, ¬p (redraw h ζ v) then e.choose else fun _ => zeroVector _
  have ht : Tendsto (fun h => redraw h ζ (V h)) (𝓝[>] 0) (𝓝 ζ) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [redraw_escape i] with h hi
    exact (redraw_outside h ζ (V h) hi).symm
  filter_upwards [ht.eventually hp] with h hh
  by_contra! hbad
  have he : V h = hbad.choose := dite_eq_left hbad
  rw [he] at hh
  exact hbad.choose_spec hh

lemma frozen_tendsto : Tendsto (fun h => frozenDraw h ξ) (𝓝[>] 0) (𝓝 ξ) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [redraw_escape i] with h hi
  exact (freeze_outside ξ hi).symm

include t in
lemma local_redraw
    (hf : G.F (frozenDraw h ξ) = proposed H N (frozenDraw h ξ))
    (hr : ∀ v, G.F (redraw h ξ v) = proposed H N (redraw h ξ v))
    (q : Q (n+2) h) (x : Point (n+2)) (hx : x ∈ core (lo q) (side h))
    (v : Choices (n+2) h) :
    G.F (redraw h ξ v) x = G.F (frozenDraw h ξ) x +
      Rare.Scale.A (weight (n+2) N) h * (chart (n+2)).affine q.val.2 (v q) x := by
  rw [hf, hr, on_core H N t.toReady (redraw h ξ v) q hx, rest_redraw, redraw_apply]
  rfl

private theorem eq_of_level (M : Rare.Model)
    (level : ∀ q, M.I → M.U q → ℝ)
    (hm : ∀ q i, Measurable (level q i)) (he : level = M.level) :
    { M with level := level, measurable := hm } = M := by
  subst level
  rfl

lemma realized_eq (hf : G.F (frozenDraw h ξ) = proposed H N (frozenDraw h ξ)) :
    (exposure H N h u).realized ξ = (tiling N G ξ t u).model := by
  refine eq_of_level (tiling N G ξ t u).model ((exposure H N h u).realized ξ).level
    ((exposure H N h u).realized ξ).measurable ?_
  funext q i v
  refine Eq.trans ?_ (UnitGrid.model_level G (weight_pos (n+2) N) (frozenDraw h ξ) t u q i v).symm
  rw [hf]
  rfl

/-- Local agreement in parameter space suffices for all sufficiently late
redraws. Thus the positivity hypothesis need only hold near the reference. -/
def data_local (he : G.F =ᶠ[𝓝 ξ] proposed H N) (shift : ℝ → Shift (n+2)) :
    FullFamily (fun h => (exposure H N h (shift h)).realized ξ) (G.profile ξ) n where
  c := G.constants (weight_pos (n+2) N)
  s := G.sliceBounds
  δ := δ G
  η := η G
  d := UnitGrid.loss (n+2)
  change := δ_limit G
  derivative := η_limit G
  removed := UnitGrid.loss_tendsto _
  tilings := by
    filter_upwards [UnitGrid.eventually_valid (weight_pos (n+2) N) G.D,
      (frozen_tendsto ξ).eventually he, redraw_eventually ξ he] with h ht hf hr
    refine ⟨δ_nonneg G h,η_nonneg G h,tiling N G ξ ht (shift h),
      realized_eq H N G ξ ht (shift h) hf,?_,?_⟩
    · exact UnitGrid.full G (weight_pos (n+2) N) (frozenDraw h ξ) ht (shift h) ξ
        (continuous_redraw h ξ) (δ_bound G h ξ) (η_bound G h ξ) (local_redraw H N G ξ ht hf hr)
    · exact UnitGrid.covers G (weight_pos (n+2) N) (frozenDraw h ξ) ht (shift h) ξ
        (continuous_redraw h ξ) (δ_bound G h ξ) (η_bound G h ξ) (local_redraw H N G ξ ht hf hr)

def data (H : Point (n+2) → ℝ) (N : ℕ) (G : Principal (n+2) (Draw (n+2)))
    (he : G.F = proposed H N) (ξ : Draw (n+2)) (shift : ℝ → Shift (n+2)) :
    FullFamily (fun h => (exposure H N h (shift h)).realized ξ) (G.profile ξ) n :=
  data_local H N G ξ (Filter.EventuallyEq.of_eq he) shift

end BerryTabor.Cube
