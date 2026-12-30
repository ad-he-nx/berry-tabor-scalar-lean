module

public import BerryTabor.ShiftRegular

@[expose] public section


/-!
# The local law with arbitrary integrable weights

Weights are signed, may be unbounded, and need not have bounded support.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology

namespace Reference
variable {d : ℕ} {X : ℝ → Spectrum} {r : Profile} {p : Test} {w : ℝ → ℝ}

def Law (d : ℕ) (X : ℝ → Spectrum) (r : Profile) (p : Test) (w : ℝ → ℝ) :=
  Tendsto (fun h => ∫ e, w e * physicalTest p (X h) (h^d) e)
    (𝓝[>] (0:ℝ)) (𝓝 (∫ e, w e * r.laplace p e))

lemma mul_i (hi : Integrable w) {g : ℝ → ℝ} (hm : Measurable g)
    (hb : ∀ x, g x ∈ Icc (0:ℝ) 1) : Integrable (fun x => w x * g x) :=
  hi.norm.mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (g x), abs_of_nonneg (hb x).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb x).2)

lemma obs_i (hi : Integrable w) (p : Test) (X : Spectrum) (ε : ℝ) :
    Integrable (fun e => w e * physicalTest p X ε e) :=
  mul_i hi (unfoldedTest_cont _ _ _ _).measurable (unfoldedTest_mem _ _ _ _)

lemma lim_i (hi : Integrable w) (p : Test) (r : Profile) :
    Integrable (fun e => w e * r.laplace p e) :=
  mul_i hi (r.laplace_measurable p) (r.laplace_mem p)

lemma simple (H : RationalLaw d X r) (p : Test) (n : ℕ) (s : SimpleFunc ℝ ℝ) :
    Law d X r p ((Icc (-(n:ℝ)) n).indicator s) := by
  let J := Icc (-(n:ℝ)) n
  let ν := volume.restrict J
  have he (f : ℝ → ℝ) (hi : Integrable f ν) :
      (∫ e, J.indicator (⇑s) e * f e) =
      ∑ c ∈ s.range, c * ∫ e in s ⁻¹' {c}, f e ∂ν := by
    simp_rw [← indicator_mul_left, integral_indicator (show MeasurableSet J from measurableSet_Icc)]
    have hl := integral_simple_pieces ν s (fun c e => c * f e) (fun c _ => hi.const_mul c)
    simpa only [integral_const_mul] using hl
  have ho (h : ℝ) : Integrable (physicalTest p (X h) (h^d)) ν :=
    integrable_unit (unfoldedTest_cont _ _ _ _).measurable (unfoldedTest_mem _ _ _ _)
  unfold Law
  unfold J at he
  simp_rw [fun h => he _ (ho h), he _ (r.integrable p ν)]
  exact tendsto_finsetSum _ fun c _ =>
    (H.setLaw _ _ p _ (s.measurableSet_fiber c)).const_mul c


lemma mul_dist {v : ℝ → ℝ} (hi : Integrable w) (hj : Integrable v)
    {g : ℝ → ℝ} (hm : Measurable g) (hb : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    dist (∫ e, w e * g e) (∫ e, v e * g e) ≤ ∫ e, ‖w e - v e‖ := by
  rw [dist_eq_norm, ← integral_sub (mul_i hi hm hb) (mul_i hj hm hb)]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono ((mul_i hi hm hb).sub (mul_i hj hm hb)).norm (hi.sub hj).norm ?_
  intro e
  dsimp only
  rw [← sub_mul, norm_mul, Real.norm_eq_abs (g e), abs_of_nonneg (hb e).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb e).2

lemma positive (H : RationalLaw d X r) (p : Test) (hm : Measurable w)
    (hi : Integrable w) (hw : ∀ e, 0 ≤ w e) : Law d X r p w := by
  let s := Scales.approx hm hw
  let v := fun n : ℕ => (Icc (-(n:ℝ)) n).indicator (⇑(s.s n))
  have hv (n : ℕ) (e : ℝ) : v n e ∈ Icc 0 (w e) := by
    unfold v
    by_cases h : e ∈ Icc (-(n:ℝ)) n
    · rw [indicator_of_mem h]; exact ⟨s.pos _ _,s.le _ _⟩
    rw [indicator_of_notMem h]
    exact ⟨le_rfl,hw _⟩
  have hj (n : ℕ) : Integrable (v n) := hi.mono'
    ((s.s n).measurable.indicator measurableSet_Icc).aestronglyMeasurable
    (.of_forall fun e => by rw [Real.norm_eq_abs,abs_of_nonneg (hv _ _).1]; exact (hv _ _).2)
  have he : Tendsto (fun n => ∫ e, ‖w e - v n e‖) atTop (𝓝 0) := by
    have hl (e : ℝ) : Tendsto (fun n => ‖w e - v n e‖) atTop (𝓝 0) := by
      have hh : Tendsto (fun n => v n e) atTop (𝓝 (w e)) := by
        apply (s.lim e).congr'
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |e|)]
          with n hn
        exact (indicator_of_mem (show e ∈ Icc (-(n:ℝ)) n from abs_le.mp hn) _).symm
      simpa using (tendsto_const_nhds (x := w e) |>.sub hh).norm
    simpa using tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := fun n e => ‖w e - v n e‖) (f := fun _ => (0:ℝ)) w
      (.of_forall fun n => (hi.sub (hj n)).norm.aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun e => by
        rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hv n e).2)]
        exact sub_le_self _ (hv n e).1) hi (.of_forall hl)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds h3)).exists
  change (∫ e, ‖w e - v n e‖) < ε/3 at hn
  filter_upwards [Metric.tendsto_nhds.mp (simple H p n (s.s n)) _ h3] with h hh
  have ho := mul_dist hi (hj n) (unfoldedTest_cont p (X h) id (h^d)).measurable
    (unfoldedTest_mem _ _ _ _)
  have hl := mul_dist hi (hj n) (r.laplace_measurable p) (r.laplace_mem p)
  rw [dist_comm] at hl
  exact lt_of_le_of_lt (dist_triangle4 _ _ _ _)
    ((add_lt_add (add_lt_add (ho.trans_lt hn) hh) (hl.trans_lt hn)).trans_eq (by ring))


theorem signed (H : RationalLaw d X r) (p : Test) (hi : Integrable w) :
    Law d X r p w := by
  let v := hi.aestronglyMeasurable.mk w
  have hm : Measurable v := hi.aestronglyMeasurable.measurable_mk
  have hv : w =ᵐ[volume] v := hi.aestronglyMeasurable.ae_eq_mk
  have hj : Integrable v := hi.congr hv
  let a := fun e => max (v e) 0
  let b := fun e => max (-v e) 0
  have ha : Integrable a := hj.sup (integrable_const_iff.mpr (Or.inl rfl))
  have hb : Integrable b := hj.neg.sup (integrable_const_iff.mpr (Or.inl rfl))
  have h1 := positive H p (hm.max measurable_const) ha (fun _ => le_max_right _ _)
  have h2 := positive H p (hm.neg.max measurable_const) hb (fun _ => le_max_right _ _)
  have he (f : ℝ → ℝ) (ia : Integrable (fun e => a e * f e))
      (ib : Integrable (fun e => b e * f e)) :
      (∫ e, w e * f e) = (∫ e, a e * f e) - ∫ e, b e * f e := by
    rw [← integral_sub ia ib]
    apply integral_congr_ae
    filter_upwards [hv] with e he
    rw [he, ← sub_mul]
    congr 1
    dsimp [a,b]
    grind
  unfold Law at *
  simp_rw [fun h => he _ (obs_i ha p (X h) (h^d)) (obs_i hb p (X h) (h^d)),
    he _ (lim_i ha p r) (lim_i hb p r)]
  exact h1.sub h2

end Reference
end BerryTabor
