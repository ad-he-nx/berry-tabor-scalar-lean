module

public import BerryTabor.RareLattice
public import BerryTabor.RareProbeScalar

@[expose] public section


/-!
# A smooth coefficient rule on a cubical action core

The chart coordinates are normalized, so the amplitude and scale constants
can vary over finitely many charts. Distances are physical sup distances.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace BerryTabor.Rare.Box
open Probe

variable {d n : ℕ} {a : Point d} {r h A b D κ : ℝ}

/-- The size of an exposed block and its first action differences. -/
def bound (d : ℕ) (b D : ℝ) : ℝ := b*(1+d) + b*d*D + D

lemma bound_nonneg (d : ℕ) (hb : 0 ≤ b) (hD : 0 ≤ D) : 0 ≤ bound d b D := by
  unfold bound
  positivity

/-- Smoothness data of the frozen level rule. Only action comparisons on
the actual core are imposed. -/
structure Block (a : Point d) (r A b D κ : ℝ) where
  chart : Chart d (Point d)
  q : Cell d
  amp : ℝ
  H : Point d → ℝ
  R : Point d → Parameters d → ℝ
  hA : 0 < A
  ha : A ≤ 1
  hb : 0 ≤ b
  hD : 0 ≤ D
  hκ : 0 < κ
  lower : A ≤ amp
  upper : amp ≤ b*A
  chart_core : ∀ x ∈ core a r, chart.Core q x
  scale : ∀ x ∈ core a r, ∀ y ∈ core a r, ∀ i,
    κ * |y i - x i| ≤ |chart.coord i y - chart.coord i x| ∧
      |chart.coord i y - chart.coord i x| ≤ D * ‖y-x‖
  measurable : Measurable H
  correction : Measurable (Function.uncurry R)
  jacobian : Measurable (fun z : Point d × Parameters d => fderiv ℝ (R z.1) z.2)
  regular : ∀ x, ParameterBounds (R x) D
  H_lip : ∀ x ∈ core a r, ∀ y ∈ core a r, |H y - H x| ≤ D * ‖y-x‖
  R_bound : ∀ x ∈ core a r, ∀ w ∈ Icc (fun _ => -1) (fun _ => 1), |R x w| ≤ D
  R_lip : ∀ x ∈ core a r, ∀ y ∈ core a r, ∀ w ∈ Icc (fun _ => -1) (fun _ => 1),
    |R y w - R x w| ≤ D * ‖y-x‖
  mixed : ∀ x ∈ core a r, ∀ y ∈ core a r, ∀ w ∈ Icc (fun _ => -1) (fun _ => 1),
    ‖fderiv ℝ (R y) w - fderiv ℝ (R x) w‖ ≤ D * ‖y-x‖

namespace Block

variable (B : Block a r A b D κ)

def level (h : ℝ) := B.chart.level B.q h B.amp B.H B.R

lemma level_measurable (h : ℝ) : Measurable (Function.uncurry (B.level h)) := by
  have hc : Continuous (fun z : Point d × CoeffVector d => B.chart.affine B.q z.2 z.1) := by
    have hc (i : Fin d) : Continuous (B.chart.coord i) := (B.chart.coordSmooth i).continuous
    unfold Chart.affine
    fun_prop
  exact ((B.measurable.comp measurable_fst).add (measurable_const.mul hc.measurable)).add
    (measurable_const.mul (B.correction.comp
      (measurable_fst.prodMk (vec_continuous.measurable.comp measurable_snd))))

lemma near (hh : 0 < h) (hs : h ≤ A) {x : Point d} (hx : x ∈ core a r)
    (v : CoeffVector d) :
    |B.level h x v - B.H x| ≤ bound d b D * A := by
  unfold level Chart.level
  rw [add_assoc,add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (B.hA.trans_le B.lower)]
  have he := mul_le_mul B.upper (B.chart.affine_bound B.q (B.chart_core x hx) v)
    (abs_nonneg _) (mul_nonneg B.hb B.hA.le)
  have he' := mul_le_mul hs (B.R_bound x hx _ (vec_box v)) (abs_nonneg _) B.hA.le
  unfold bound
  have hb := B.hb
  have hd := B.hD
  have hA := B.hA
  linarith only [he,he',show 0 ≤ b*d*D*A by positivity]

lemma variation (hh : 0 < h) (hs : h ≤ A) {x y : Point d}
    (hx : x ∈ core a r) (hy : y ∈ core a r) (v : CoeffVector d) :
    |(B.level h y v - B.H y) - (B.level h x v - B.H x)| ≤ bound d b D * A * ‖y-x‖ := by
  unfold level Chart.level
  simp only [add_assoc,add_sub_cancel_left]
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hh,abs_of_pos (B.hA.trans_le B.lower)]
  have he := mul_le_mul B.upper (B.chart.affine_variation B.q
    (fun i => (B.scale x hx y hy i).2) v) (abs_nonneg _) (mul_nonneg B.hb B.hA.le)
  have he' := mul_le_mul hs (B.R_lip x hx y hy _ (vec_box v)) (abs_nonneg _) B.hA.le
  unfold bound
  have hb := B.hb
  have hA := B.hA
  linarith only [he,he',show 0 ≤ b*(1+d)*A*‖y-x‖ by positivity]

lemma distance (hh : 0 < h) (hs : h ≤ A) {x y : Point d}
    (hx : x ∈ core a r) (hy : y ∈ core a r) (v : CoeffVector d) :
    |B.level h y v - B.level h x v| ≤ (bound d b D + D) * ‖y-x‖ := by
  have hb := (B.variation hh hs hx hy v).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (bound_nonneg d B.hb B.hD) B.ha) (norm_nonneg _))
  have he := abs_add_le ((B.level h y v - B.H y) - (B.level h x v - B.H x)) (B.H y - B.H x)
  ring_nf at he
  rw [add_mul]
  refine le_trans ?_ (add_le_add hb (B.H_lip x hx y hy))
  convert he using 1
  ring_nf

variable {a' : Point (n+1)} (G : Block a' r A b D κ)

def exposure (h : ℝ) {x y : Point (n+1)} (hx : x ∈ core a' r) (hy : y ∈ core a' r) :
    PairExposure (vectorLaw (n+1)) (G.level h x) (G.level h y)
      h A ‖y-x‖ κ D (2*Probe.upper) := by
  let k := (coordinate_max x y).choose
  have hk := (mul_le_mul_of_nonneg_left (coordinate_max x y).choose_spec
    G.hκ.le).trans (G.scale x hx y hy k).1
  have hd (z : Point (n+1)) := (G.regular z).smooth.differentiable (by simp)
  refine G.chart.pairExposure G.q k (G.chart_core x hx) G.lower (norm_nonneg _)
    G.hD hk (fun w _ => hd x w) (G.regular x).first
    (fun w _ => (hd y w).sub (hd x w)) ?_
  intro w hw
  rw [fderiv_sub (hd y w) (hd x w)]
  exact G.mixed x hx y hy w hw

end Block
end BerryTabor.Rare.Box
