module

public import BerryTabor.RarePrincipalProfile

@[expose] public section


/-!
# Principal symbols, one full cube and its exposed redraw

The random level rule on the full cube is the principal function evaluated
at a redrawn parameter. Its C¹ difference from the reference parameter
controls the full-domain projection error.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace BerryTabor.Rare.Box.Principal

variable {n : ℕ} {Z : Type} [TopologicalSpace Z] (G : Principal (n+2) Z)
    {c : Constants} {h δ η d : ℝ} (T : Tiling n c h)

/-- An exact comparison with any continuous redraw. The local equality
only needs to hold on the clipped cells. -/
def fullCube (z : Z) {φ : T.Draws → Z} (hφ : Continuous φ)
    (hδ : ∀ x ∈ core 0 1, ∀ v, |G.F (φ v) x - G.F z x| ≤ δ)
    (hη : ∀ x ∈ core 0 1, ∀ v, |partial₀ (G.F (φ v)) x - partial₀ (G.F z) x| ≤ η)
    (hl : T.Local (fun x v => G.F (φ v) x))
    (hd : Pairwise (Function.onFun Disjoint T.region))
    (hs : T.union ⊆ core 0 1)
    (hm : volume.real (core 0 1 \ T.union) ≤ d) :
    FullCube T G.sliceBounds (G.profile z) δ η d where
  a := 0
  side := 1
  reference := G.F z
  proposed x v := G.F (φ v) x
  measurable := (G.smooth z).continuous.measurable
  target := G.target z
  B := G.longitudinal hφ
  F := G.longitudinal (φ := fun _ : T.Draws => z) continuous_const
  width := (one_pow _).le
  change := hδ
  derivative := hη
  regular := by
    intro x hx y hy v
    change |partial₀ (G.F (φ v)) x - partial₀ (G.F (φ v)) y| ≤
      G.D / G.m * G.m * ‖x - y‖
    rw [div_mul_cancel₀ _ G.m_pos.ne']
    exact G.partial_lip (φ v) hy hx
  on_cells := hl
  disjoint := hd
  subset := hs
  missing := hm

end BerryTabor.Rare.Box.Principal
