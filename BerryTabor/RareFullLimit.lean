module

public import BerryTabor.RareFullCube

@[expose] public section


/-!
# Conditional local law for smooth shifted lattices in one reference cube

The geometric witnesses are independent of the test and the energy window.
They may vary with h. The coefficient law is the actual compact probe.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace BerryTabor.Rare.Box

variable {n : ℕ} {c : Constants} {h : ℝ} {T : Tiling n c h} {s : SliceBounds}
    {r : Profile} {δ η d : ℝ}

def Longitudinal.subcube {k : ℕ} {U : Type} [MeasurableSpace U] {f : Point (k+1) → U → ℝ}
    {x y : Point (k+1)} {r t m : ℝ} (B : Longitudinal f x r m)
    (ht : 0 ≤ t) (hs : core y t ⊆ core x r) : Longitudinal f y t m where
  J := B.J
  pos := B.pos
  side := ht
  measurable := B.measurable
  jacobian := B.jacobian
  derivative z hz := B.derivative z (hs hz)
  lower z hz := B.lower z (hs hz)

namespace FullCube

variable (G : FullCube T s r δ η d)

def Covers : Prop := ∀ q, core (T.P.data q).x (T.P.side q) ⊆ core G.a G.side

/-- Only the longitudinal bound for the full proposed map is needed.
Agreement on retained cells transfers the cube estimate to each block. -/
theorem cubes (hc : G.Covers) (q : T.Q) :
    Nonempty (Model.SiteField.CubeSlice (T.field.image q) (1 / s.m * Scale.width c.β h^(n+1))) := by
  rw [← G.on_cells.image q]
  have hs := G.B.subcube (T.positive.le.trans (T.P.large q)) (hc q)
  exact ⟨hs.cubeSlice T.law (T.P.data q).region_subset (T.P.small q)⟩

def toRegular (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hc : G.Covers) :
    Scale.Regular T.model r n (c.params n) (c.bounds n s) h δ η d :=
  T.regular (s := s) hδ hη (G.cubes hc) G.rectangle

end FullCube

/-- The assumptions concern only the geometry, derivatives and finite
coefficient realization of the model on the chosen charts. -/
structure FullFamily (M : ℝ → Model) (r : Profile) (n : ℕ) where
  c : Constants
  s : SliceBounds
  δ : ℝ → ℝ
  η : ℝ → ℝ
  d : ℝ → ℝ
  change : Tendsto δ (𝓝[>] 0) (𝓝 0)
  derivative : Tendsto η (𝓝[>] 0) (𝓝 0)
  removed : Tendsto d (𝓝[>] 0) (𝓝 0)
  tilings : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ δ h ∧ 0 ≤ η h ∧ ∃ T : Tiling n c h,
    M h = T.model ∧ ∃ G : FullCube T s r (δ h) (η h) (d h), G.Covers

namespace FullFamily

variable {M : ℝ → Model} (H : FullFamily M r n)

def data : Data M r n where
  c := H.c
  s := H.s
  δ := H.δ
  η := H.η
  d := H.d
  change := H.change
  derivative := H.derivative
  removed := H.removed
  tilings := by
    filter_upwards [H.tilings] with h hh
    obtain ⟨hδ,hη,T,he,G,hc⟩ := hh
    exact ⟨hδ,hη,T,he,G.cubes hc,⟨G.rectangle⟩⟩

include H in
theorem smallBlocks {l u : ℝ} (hlu : l < u) (p : Test) :
    SmallBlocks (Band.physical hlu) r p (n+2) M :=
  H.data.family.smallBlocks hlu p

include H in
theorem conditional_limit {l u : ℝ} (hlu : l < u) (p : Test) :
    Tendsto (conditionalAverage (Band.physical hlu) p (n+2) M)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ e, r.laplace p e ∂uniformBand l u)) :=
  H.data.conditional_limit hlu p

end FullFamily
end BerryTabor.Rare.Box
