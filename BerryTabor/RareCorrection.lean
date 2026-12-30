module

public import BerryTabor.JetBase

@[expose] public section


/-!
# Tiling with a local lower symbol

The paired energy estimates use the uncorrected frozen principal symbol
at scale zero. The full-cube density comparison uses the corrected symbol
at the actual scale. The tiling geometry and discarded volume are identical
to those for the principal symbol.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace BerryTabor.Jet
open Probe Rare.Box
open Rare.Box.UnitGrid (Q I point active Ready lo side Valid principalTiling)
open Cube (weight weight_pos proposed redraw Choices frozenDraw)
open Cube.Varying (State path)

variable {d n : ℕ} {Z : Type} [TopologicalSpace Z]

/-- Enlarge the derivative constant to include the correction estimates. -/
def enlarge (G : Principal d Z) (D : ℝ) : Principal d Z :=
  { G with
    D := max G.D D
    D_ge := G.D_ge.trans (le_max_left _ _)
    first := fun z x hx => (G.first z x hx).trans (le_max_left _ _)
    second := fun z x hx => (G.second z x hx).trans (le_max_left _ _) }

def correctedBlock {x : Point d} {r A b D E κ : ℝ}
    (B : Block x r A b E κ) (R : Point d → Parameters d → ℝ)
    (hR : Bounds R D) (hle : D ≤ E) (hs : core x r ⊆ core 0 1) :
    Block x r A b E κ :=
  { B with
    R := R
    correction := hR.correction
    jacobian := hR.jacobian
    regular := fun y => {
      nonneg := B.hD
      smooth := (hR.regular y).smooth
      first w hw := ((hR.regular y).first w hw).trans hle
      second w hw := ((hR.regular y).second w hw).trans hle }
    R_bound := fun _ hx w hw => (hR.size _ (hs hx) w hw).trans hle
    R_lip := fun _ hx _ hy w hw => (hR.lip _ (hs hx) _ (hs hy) w hw).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    mixed := fun _ hx _ hy w hw => (hR.mixed _ (hs hx) _ (hs hy) w hw).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) }

variable (T : Rule (n+2)) (H : Point (n+2) → ℝ) (N : ℕ) (ξ : Draw (n+2))
    (G : Principal (n+2) (State (n+2))) (D : ℝ) {h : ℝ}
    (t : Valid (weight (n+2) N) (max G.D D) h)
    (hb : ∀ q : Q (n+2) h, Bounds (Rq T H N ξ h q) D) (u : Shift (n+2))

def base (h : ℝ) (ξ : Draw (n+2)) : State (n+2) := (frozenDraw h ξ, Cube.Varying.clip 0)

lemma base_limit : Tendsto (fun h => base h ξ) (𝓝[>] 0) (𝓝 (ξ,Cube.Varying.clip 0)) :=
  (Cube.frozen_tendsto ξ).prodMk_nhds tendsto_const_nhds

abbrev original :=
  principalTiling (enlarge G D) (weight_pos (n+2) N) (base h ξ) t u

def tiling : Tiling n ((enlarge G D).constants (weight_pos (n+2) N)) h :=
  { original N ξ G D t u with
    B := fun q => correctedBlock ((original N ξ G D t u).B q)
      (Rq T H N ξ h q) (hb q) (le_max_right _ _) (UnitGrid.subset t.toReady.pos q)
    slope := (original N ξ G D t u).slope }

lemma tiling_level (hf : G.F (base h ξ) = proposed H N (frozenDraw h ξ))
    (q : Q (n+2) h) (x : Point (n+2)) (v : CoeffVector (n+2)) :
    ((tiling T H N ξ G D t hb u).B q).level h x v = level T H N ξ h q x v := by
  change G.F (base h ξ) x + Rare.Scale.A (weight (n+2) N) h *
      (Cube.chart (n+2)).affine q.val.2 v x + h * Rq T H N ξ h q x (vec v) = _
  rw [hf]
  rfl

lemma tiling_model_level (hf : G.F (base h ξ) = proposed H N (frozenDraw h ξ))
    (q : Q (n+2) h) (i : I (n+2) h) (v : CoeffVector (n+2)) :
    (tiling T H N ξ G D t hb u).model.level q i v =
      level T H N ξ h q (point h u i) v :=
  tiling_level T H N ξ G D t hb u hf q _ v

variable (hf : G.F (base h ξ) = proposed H N (frozenDraw h ξ))
    (hl : ∀ q : Q (n+2) h, ∀ x ∈ core (lo q) (side h), ∀ v : Choices (n+2) h,
      G.F (path h ξ v) x = level T H N ξ h q x (v q))

def full : FullCube (tiling T H N ξ G D t hb u) G.sliceBounds (G.profile (ξ,Cube.Varying.clip 0))
    (Cube.Varying.bound G.F ξ h)
    (Cube.Varying.bound (fun z => partial₀ (G.F z)) ξ h) (UnitGrid.loss (n+2) h) :=
  G.fullCube (tiling T H N ξ G D t hb u) (ξ,Cube.Varying.clip 0)
    (Cube.Varying.path_continuous h ξ)
    (Cube.Varying.le_bound G.F ξ G.continuous h)
    (Cube.Varying.le_bound (fun z => partial₀ (G.F z)) ξ G.partial_cont h)
    (fun q x hx v => (hl q x (UnitGrid.region_core (enlarge G D) (weight_pos (n+2) N)
      (base h ξ) t u q hx) v).trans (tiling_level T H N ξ G D t hb u hf q x (v q)).symm)
    (UnitGrid.tiling_disjoint (enlarge G D) (weight_pos (n+2) N) (base h ξ) t u)
    (UnitGrid.tiling_subset (enlarge G D) (weight_pos (n+2) N) (base h ξ) t u)
    (UnitGrid.tiling_missing (enlarge G D) (weight_pos (n+2) N) (base h ξ) t u)

lemma covers : (full T H N ξ G D t hb u hf hl).Covers := fun q =>
  UnitGrid.subset t.toReady.pos q

lemma adjusted_zero (T : Rule d) (H : Point d → ℝ) (N : ℕ) (ξ : Draw d) :
    adjusted T H N (ξ, Cube.Varying.clip 0) = proposed H N ξ := by
  ext x
  simp [adjusted,Rule.symbol,Cube.Varying.clip_zero]

lemma adjusted_path {h : ℝ} (hh : (Cube.Varying.clip h).val = h) (v : Choices (n+2) h) :
    adjusted T H N (path h ξ v) = T.symbol (proposed H N (redraw h ξ v)) h := by
  simp only [adjusted,path,hh]

/-- Constructor independent of the particular representation of the
background split in the original infinite product space. -/
def family (he : G.F =ᶠ[𝓝 (ξ,Cube.Varying.clip 0)] adjusted T H N)
    (bound : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ q : Q (n+2) h, Bounds (Rq T H N ξ h q) D)
    (eq : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ q : Q (n+2) h, ∀ x ∈ core (lo q) (side h),
      ∀ v : Choices (n+2) h, T.symbol (proposed H N (redraw h ξ v)) h x =
        level T H N ξ h q x (v q))
    (s : ℝ → Shift (n+2)) (M : ℝ → Rare.Model)
    (model_eq : ∀ h : ℝ, ∀ (t : Valid (weight (n+2) N) (max G.D D) h)
      (hb : ∀ q : Q (n+2) h, Bounds (Rq T H N ξ h q) D),
      G.F (base h ξ) = proposed H N (frozenDraw h ξ) →
      M h = (tiling T H N ξ G D t hb (s h)).model) :
    FullFamily M (G.profile (ξ,Cube.Varying.clip 0)) n where
  c := (enlarge G D).constants (weight_pos (n+2) N)
  s := G.sliceBounds
  δ := Cube.Varying.bound G.F ξ
  η := Cube.Varying.bound (fun z => partial₀ (G.F z)) ξ
  d := UnitGrid.loss (n+2)
  change := Cube.Varying.bound_limit G.F ξ G.continuous
  derivative := Cube.Varying.bound_limit (fun z => partial₀ (G.F z)) ξ G.partial_cont
  removed := UnitGrid.loss_tendsto _
  tilings := by
    filter_upwards [UnitGrid.eventually_valid (weight_pos (n+2) N) (max G.D D),
      (base_limit ξ).eventually he, Cube.Varying.path_eventually ξ he,
      Cube.Varying.clip_eq, bound, eq] with h ht hf hr hh hb hl
    have hf' : G.F (base h ξ) = proposed H N (frozenDraw h ξ) :=
      hf.trans (adjusted_zero T H N (frozenDraw h ξ))
    have hl' (q : Q (n+2) h) (x) (hx : x ∈ core (lo q) (side h)) (v : Choices (n+2) h) :
        G.F (path h ξ v) x = level T H N ξ h q x (v q) := by
      rw [hr v, adjusted_path T H N ξ hh v]
      exact hl q x hx v
    exact ⟨Cube.Varying.bound_nonneg G.F ξ G.continuous h,
      Cube.Varying.bound_nonneg (fun z => partial₀ (G.F z)) ξ G.partial_cont h,
      tiling T H N ξ G D ht hb (s h), model_eq h ht hb hf',
      full T H N ξ G D ht hb (s h) hf' hl', covers T H N ξ G D ht hb (s h) hf' hl'⟩

end BerryTabor.Jet
