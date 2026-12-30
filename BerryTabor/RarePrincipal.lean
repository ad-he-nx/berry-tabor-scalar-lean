module

public import BerryTabor.RareFullLimit

@[expose] public section


/-!
# Compact families of principal symbols on the unit action cube

The level is the principal symbol itself. Its first longitudinal partial
derivative has a positive lower bound. Uniform first and second derivative
bounds on the unit cube follow from compactness and joint continuity.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace BerryTabor.Rare.Box

def axis (d : ℕ) : Point d := fun k => if k.val = 0 then 1 else 0

def partial₀ {d : ℕ} (f : Point d → ℝ) (x : Point d) : ℝ :=
  fderiv ℝ f x (axis d)

/-- Parameterized C² functions and constants used uniformly on the core. -/
structure Principal (d : ℕ) (Z : Type) [TopologicalSpace Z] where
  F : Z → Point d → ℝ
  smooth : ∀ z, ContDiff ℝ 2 (F z)
  continuous : Continuous (Function.uncurry F)
  derivative : Continuous (fun p : Z × Point d => fderiv ℝ (F p.1) p.2)
  D : ℝ
  D_ge : 1 ≤ D
  first : ∀ z, ∀ x ∈ core 0 1, ‖fderiv ℝ (F z) x‖ ≤ D
  second : ∀ z, ∀ x ∈ core 0 1, ‖fderiv ℝ (fderiv ℝ (F z)) x‖ ≤ D
  m : ℝ
  m_pos : 0 < m
  lower : ∀ z, ∀ x ∈ core 0 1, m ≤ partial₀ (F z) x

namespace Principal

variable {d n : ℕ} {Z : Type} [TopologicalSpace Z]

/-- Constructor using compactness of the family in the C² topology. -/
def ofCompact [CompactSpace Z] (F : Z → Point d → ℝ)
    (smooth : ∀ z, ContDiff ℝ 2 (F z)) (continuous : Continuous (Function.uncurry F))
    (derivative : Continuous (fun p : Z × Point d => fderiv ℝ (F p.1) p.2))
    (second : Continuous (fun p : Z × Point d => fderiv ℝ (fderiv ℝ (F p.1)) p.2))
    {m : ℝ} (hm : 0 < m) (lower : ∀ z, ∀ x ∈ core 0 1, m ≤ partial₀ (F z) x) :
    Principal d Z := by
  let s : Set (Z × Point d) := univ ×ˢ core 0 1
  have hc : IsCompact s := isCompact_univ.prod isCompact_Icc
  let h1 := hc.exists_bound_of_continuousOn (f := fun p => fderiv ℝ (F p.1) p.2) derivative.continuousOn
  let h2 := hc.exists_bound_of_continuousOn (f := fun p => fderiv ℝ (fderiv ℝ (F p.1)) p.2) second.continuousOn
  exact {
    F := F
    smooth := smooth
    continuous := continuous
    derivative := derivative
    D := max 1 (max h1.choose h2.choose)
    D_ge := le_max_left _ _
    first := fun z x hx => (h1.choose_spec (z,x) ⟨mem_univ _,hx⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    second := fun z x hx => (h2.choose_spec (z,x) ⟨mem_univ _,hx⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    m := m
    m_pos := hm
    lower := lower }

variable (G : Principal d Z)

lemma D_nonneg : 0 ≤ G.D := zero_le_one.trans G.D_ge

def constants {a : ℝ} (ha : 0 < a) : Constants where
  a := a
  b := 1
  β := 1
  m := G.m
  κ := 1
  D := G.D
  V := 3^d
  a_pos := ha
  b_nonneg := zero_le_one
  β_pos := zero_lt_one
  m_pos := G.m_pos
  κ_pos := zero_lt_one
  κ_le := le_rfl
  D_nonneg := G.D_nonneg

def sliceBounds : SliceBounds where
  m := G.m
  L := G.D / G.m
  V := 1
  m_pos := G.m_pos
  L_nonneg := div_nonneg G.D_nonneg G.m_pos.le

lemma partial_cont : Continuous (fun p : Z × Point d => partial₀ (G.F p.1) p.2) :=
  G.derivative.clm_apply continuous_const

lemma value_lip (z : Z) {x y : Point d} (hx : x ∈ core 0 1) (hy : y ∈ core 0 1) :
    |G.F z y - G.F z x| ≤ G.D * ‖y-x‖ := by
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => (G.smooth z).differentiable (by simp) p) (G.first z) hx hy
  rw [Real.norm_eq_abs] at he
  exact he

lemma partial_lip (z : Z) {x y : Point d} (hx : x ∈ core 0 1) (hy : y ∈ core 0 1) :
    |partial₀ (G.F z) y - partial₀ (G.F z) x| ≤ G.D * ‖y-x‖ := by
  have hc : ContDiff ℝ 1 (fderiv ℝ (G.F z)) := (G.smooth z).fderiv_right (by norm_num)
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hc.differentiable (by simp) p) (G.second z) hx hy
  have hb : ‖axis d‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    unfold axis
    split <;> simp
  unfold partial₀
  rw [← Real.norm_eq_abs, ← sub_apply]
  exact ((fderiv ℝ (G.F z) y - fderiv ℝ (G.F z) x).le_of_opNorm_le he _).trans
    (mul_le_of_le_one_right (mul_nonneg G.D_nonneg (norm_nonneg _)) hb)

end Principal
end BerryTabor.Rare.Box
