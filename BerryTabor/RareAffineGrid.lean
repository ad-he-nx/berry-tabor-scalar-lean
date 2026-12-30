module

public import BerryTabor.RarePairLimit
public import BerryTabor.RarePerturbation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


/-!
# Connecting the exposed affine variations to the dyadic estimate
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace BerryTabor.Rare

/-- Mean-value estimate on the parameter box, usable for both the
remainder and its two-site difference. -/
lemma coeff_diff {F : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x, inBox x → DifferentiableAt ℝ F x)
    (hb : ∀ x, inBox x → ‖fderiv ℝ F x‖ ≤ M)
    (x : ℝ × ℝ) (hx : inBox x) (y : ℝ × ℝ) (hy : inBox y) :
    |F x - F y| ≤ M * (|x.2 - y.2| + |x.1 - y.1|) := by
  have hc : Convex ℝ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have he := hc.norm_image_sub_le_of_norm_fderiv_le hd hb hy hx
  rw [Real.norm_eq_abs, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
    Real.norm_eq_abs] at he
  refine he.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hM)
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · exact le_add_of_nonneg_right (abs_nonneg _)

/-- The base derivative bound implies the required lower bound within
each transverse fibre. This version accommodates either monotonicity sign. -/
lemma slope_from_deriv {F : ℝ → ℝ} {x y m : ℝ}
    (hd : ∀ z ∈ uIcc x y, DifferentiableAt ℝ F z)
    (hb : ∀ z ∈ uIcc x y, m ≤ |deriv F z|) :
    m * |x-y| ≤ |F x - F y| := by
  have hxy : ∀ a b : ℝ, a < b → uIcc x y = Icc a b → m * |a-b| ≤ |F a - F b| := by
    intro a b hab he
    rw [he] at hd hb
    have hc : ContinuousOn F (Icc a b) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
    have hd' : DifferentiableOn ℝ F (Ioo a b) :=
      fun z hz => (hd z (Ioo_subset_Icc_self hz)).differentiableWithinAt
    obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope F hab hc hd'
    have h := hb z (Ioo_subset_Icc_self hz)
    rw [hz', abs_div, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne'))] at h
    simpa only [abs_sub_comm a b, abs_sub_comm (F a) (F b)] using h
  rcases lt_trichotomy x y with h | h | h
  · exact hxy _ _ h (uIcc_of_le h.le)
  · simp [h]
  · rw [abs_sub_comm x y, abs_sub_comm (F x) (F y)]
    exact hxy _ _ h (uIcc_of_ge h.le)

namespace Model

/-- Coordinate-level hypotheses for a grid at one scale. -/
structure AffineGrid (M : Model) (n N : ℕ) (h A r m K V κ D L : ℝ) where
  grid : Lattice M.Q M.I n
  active : grid.active = M.active
  h_pos : 0 < h
  r_le : r ≤ 1
  h_le_r : h ≤ r
  amplitude : h ^ (n + 1) ≤ A
  small : h * D ≤ κ / 16 * A
  depth : Grid.radius r N < h
  regular : grid.Regular h r m
  cubes : (Fintype.card M.Q : ℝ) * (3 * r) ^ (n + 2) ≤ V
  near : ∀ q, ∀ i ∈ M.active q,
    ∀ᵐ u ∂M.law q, |M.level q i u - grid.H q i| ≤ K * A
  variation : ∀ q, ∀ i ∈ M.active q, ∀ j ∈ M.active q, j ≠ i →
    ∀ᵐ u ∂M.law q, |(M.level q j u - grid.H q j) - (M.level q i u - grid.H q i)| ≤
      K * A * grid.δ q i j
  exposure : ∀ q, ∀ i ∈ M.active q, ∀ j ∈ M.active q, j ≠ i →
    Nonempty (PairExposure (M.law q) (M.level q i) (M.level q j) h A (grid.δ q i j) κ D L)

variable {n N : ℕ} {h A r m K V κ D L : ℝ}

def AffineGrid.input {M : Model} (H : M.AffineGrid n N h A r m K V κ D L)
    (hL : 0 ≤ L) (hk : 0 < κ) (hk' : κ ≤ 1) :
    M.PairInput n N h A r m K (32 * L ^ 2 / κ) V where
  grid := H.grid
  active := H.active
  h_pos := H.h_pos
  r_le := H.r_le
  h_le_r := H.h_le_r
  amplitude := H.amplitude
  depth := H.depth
  regular := H.regular
  cubes := H.cubes
  near := H.near
  variation := H.variation
  joint := by
    intro q i hi j hj hji
    obtain ⟨X⟩ := H.exposure q i hi j hj hji
    rw [← H.active] at hi hj
    have hs := H.regular.separation q i hi j hj hji
    exact X.joint (M.measurable q i) (M.measurable q j) hL H.h_pos.le
      ((pow_pos H.h_pos _).trans_le H.amplitude) (H.h_pos.trans_le hs.1)
      (hs.2.trans H.r_le) hk hk' H.small

theorem affine_pair_limit {B : Band} {p : Test} {T W : ℝ}
    {M : ℝ → Model} {depth : ℝ → ℕ} {amplitude width : ℝ → ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hL : 0 ≤ L) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hw : TestWindow B p T) (hT : 0 ≤ T) (hint : IntervalBound B.μ W) (hW : 0 ≤ W)
    (H : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty ((M h).AffineGrid n (depth h) h (amplitude h) (width h) m K V κ D L))
    (hr : Tendsto width (𝓝[>] 0) (𝓝 0))
    (hs : Tendsto (fun h => (depth h : ℝ) * (h / amplitude h)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => ((M h).experiment B p (h^(n+2))).pairError B.μ)
      (𝓝[>] 0) (𝓝 0) := by
  refine pair_limit (J := 32 * L ^ 2 / κ) (V := V) hm hK (by positivity) hw hT hint hW ?_ hr hs
  filter_upwards [H] with h hh
  obtain ⟨t⟩ := hh
  exact ⟨t.input hL hk hk'⟩

end Model
end BerryTabor.Rare
