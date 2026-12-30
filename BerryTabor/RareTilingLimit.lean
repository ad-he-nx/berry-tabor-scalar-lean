module

public import BerryTabor.RareTiling

@[expose] public section


/-!
# The conditional local law on shifted cores

All geometrical and derivative estimates are independent of the test
function and of the interval on which the origin is sampled.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace BerryTabor.Rare.Box

/-- Longitudinal derivative control and total transverse volume on the
full reference rectangles. -/
structure SliceBounds where
  m : ℝ
  L : ℝ
  V : ℝ
  m_pos : 0 < m
  L_nonneg : 0 ≤ L

def Constants.bounds (c : Constants) (n : ℕ) (s : SliceBounds) : Scale.Bounds where
  C := Probe.upper
  W := Probe.lipschitz
  D := 1
  R := c.R n
  V := c.V
  F := ((↑(n+1) : ℝ)+1) * c.V
  S := 1 / s.m
  m := s.m
  L := s.L
  T := s.V
  D_nonneg := zero_le_one
  R_nonneg := c.R_nonneg n
  S_nonneg := div_nonneg zero_le_one s.m_pos.le
  m_pos := s.m_pos
  L_nonneg := s.L_nonneg

variable {n : ℕ} {c : Constants} {h : ℝ} {r : Profile} {s : SliceBounds}

def Tiling.regular (T : Tiling n c h) {δ η d : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (cube : ∀ q, Nonempty (Model.SiteField.CubeSlice (T.field.image q)
      (1 / s.m * Scale.width c.β h^(n+1))))
    (rectangle : Rectangle T.field.kept r s.m s.L δ η s.V d) :
    Scale.Regular T.model r n (c.params n) (c.bounds n s) h δ η d where
  grid := T.grid
  X := T.field
  joint := T.joint
  area := T.P.area T.positive T.width T.count
  faces := T.P.faces T.positive T.width T.count
  cube := cube
  rectangle := rectangle
  δ_nonneg := hδ
  η_nonneg := hη

/-- A family can have any cube and lattice types at each positive scale.
Only eventually small positive h matter. -/
structure Data (M : ℝ → Model) (r : Profile) (n : ℕ) where
  c : Constants
  s : SliceBounds
  δ : ℝ → ℝ
  η : ℝ → ℝ
  d : ℝ → ℝ
  change : Tendsto δ (𝓝[>] 0) (𝓝 0)
  derivative : Tendsto η (𝓝[>] 0) (𝓝 0)
  removed : Tendsto d (𝓝[>] 0) (𝓝 0)
  tilings : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ δ h ∧ 0 ≤ η h ∧ ∃ T : Tiling n c h,
    M h = T.model ∧
    (∀ q, Nonempty (Model.SiteField.CubeSlice (T.field.image q)
      (1 / s.m * Scale.width c.β h^(n+1)))) ∧
    Nonempty (Rectangle T.field.kept r s.m s.L (δ h) (η h) s.V (d h))

namespace Data

variable {M : ℝ → Model} (H : Data M r n)

def family : Scale.Family M r n where
  P := H.c.params n
  B := H.c.bounds n H.s
  δ := H.δ
  η := H.η
  d := H.d
  change := H.change
  derivative := H.derivative
  removed := H.removed
  regular := by
    filter_upwards [H.tilings] with h hh
    obtain ⟨hδ,hη,T,he,hc,⟨Y⟩⟩ := hh
    rw [he]
    exact ⟨T.regular (s := H.s) hδ hη hc Y⟩

include H in
theorem conditional_limit {l u : ℝ} (hlu : l < u) (p : Test) :
    Tendsto (conditionalAverage (Band.physical hlu) p (n+2) M)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ e, r.laplace p e ∂uniformBand l u)) :=
  H.family.conditional_limit hlu p

end Data
end BerryTabor.Rare.Box
