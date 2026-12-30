module

public import BerryTabor.RareBlock

@[expose] public section


/-!
# Scalar site data on a cubical core

All scalar branches use the same coefficient law. Their joint density
is measurable in both action and remaining parameters.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace BerryTabor.Rare.Box.Block
open Probe

variable {d : ℕ} {a : Point d} {r h A b D κ : ℝ} (B : Block a r A b D κ)
    (hh : 0 < h) (hs : h*D ≤ A/2)

def site (x : Point d) :
    Site (vectorLaw d) weight (vectorLaw d) (B.level h x) (A/2) 1 :=
  B.chart.levelSite B.q B.H B.R x B.lower B.hA hh.le hs (B.regular x)

lemma value (x : Point d) (v : CoeffVector d) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ((B.site hh hs x).branch v).f u = B.level h x (insertConstant (v,u)) := by
  change B.H x + B.amp * B.chart.slopes B.q v x + B.amp * u + h * B.R x (line v u) = _
  rw [level, Chart.level, B.chart.affine_constant B.q v x hu,line_on _ hu]
  ring

lemma jacobian_eq (x : Point d) (v : CoeffVector d) (u : ℝ) :
    ((B.site hh hs x).branch v).J u =
      B.amp + h * fderiv ℝ (B.R x) (line v u) (unitDir d) := rfl

lemma jacobian_distance (h1 : h ≤ A) {x y : Point d} (hx : x ∈ core a r)
    (hy : y ∈ core a r) (v : CoeffVector d) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    |((B.site hh hs y).branch v).J u - ((B.site hh hs x).branch v).J u| ≤
      (bound d b D + D) * ‖y-x‖ := by
  rw [B.jacobian_eq, B.jacobian_eq, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_pos hh, ← Real.norm_eq_abs, ← sub_apply]
  have hb := (fderiv ℝ (B.R y) (line v u) - fderiv ℝ (B.R x) (line v u)).le_of_opNorm_le
    (B.mixed x hx y hy _ (line_in v hu)) (unitDir d)
  have he := hb.trans (mul_le_of_le_one_right (mul_nonneg B.hD (norm_nonneg _))
    (unitDir_bound d))
  refine (mul_le_of_le_one_left (norm_nonneg _) (h1.trans B.ha)).trans (he.trans ?_)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (bound_nonneg d B.hb B.hD))
    (norm_nonneg _)

lemma density_measurable (e : ℝ) :
    Measurable (fun x => (B.site hh hs x).mix.mean e) := by
  let G (p : Point d × CoeffVector d) := (B.site hh hs p.1).branch p.2
  have hc : Continuous (fun p : Point d × CoeffVector d => B.chart.slopes B.q p.2 p.1) := by
    have hc (i : Fin d) : Continuous (B.chart.coord i) := (B.chart.coordSmooth i).continuous
    unfold Chart.slopes
    fun_prop
  have hl : Measurable (fun p : (Point d × CoeffVector d) × ℝ =>
      (p.1.1,line p.1.2 p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk (line_continuous.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hf : Measurable (fun p : (Point d × CoeffVector d) × ℝ => (G p.1).f p.2) :=
    (((B.measurable.comp (measurable_fst.comp measurable_fst)).add
      (measurable_const.mul (hc.measurable.comp measurable_fst))).add
      (measurable_const.mul measurable_snd)).add
      (measurable_const.mul (B.correction.comp hl))
  have hj : Measurable (fun p : (Point d × CoeffVector d) × ℝ => (G p.1).J p.2) := by
    have ht : Measurable (fun p : (Point d × CoeffVector d) × ℝ =>
        fderiv ℝ (B.R p.1.1) (line p.1.2 p.2) (unitDir d)) :=
      (ContinuousLinearMap.apply ℝ ℝ (unitDir d)).continuous.measurable.comp (B.jacobian.comp hl)
    exact measurable_const.add (measurable_const.mul ht)
  have hm := Branch.joint_density (a := fun _ => -1) (b := fun _ => 1) G
    density_smooth.continuous.measurable measurable_const measurable_const hf hj
  have hme := hm.comp (measurable_id.prodMk (measurable_const (a := e)))
  exact (hme.stronglyMeasurable.integral_prod_right' (ν := vectorLaw d)).measurable

end BerryTabor.Rare.Box.Block
