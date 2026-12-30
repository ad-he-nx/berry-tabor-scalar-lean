module

public import BerryTabor.ScaleBound

@[expose] public section


/-! # Replacing a physical test by a test at a variable, integrable scale -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

structure Scales (w : ℝ → ℝ) where
  s : ℕ → SimpleFunc ℝ ℝ
  pos : ∀ n e, 0 ≤ s n e
  le : ∀ n e, s n e ≤ w e
  lim : ∀ e, Tendsto (fun n => s n e) atTop (𝓝 (w e))

def Scales.approx {w : ℝ → ℝ} (hm : Measurable w) (hw : ∀ e, 0 ≤ w e) :
    Scales w where
  s n := (SimpleFunc.eapprox (fun e => ENNReal.ofReal (w e)) n).map ENNReal.toReal
  pos _ _ := ENNReal.toReal_nonneg
  le n e := by
    have hh := le_iSup (fun k => SimpleFunc.eapprox (fun e => ENNReal.ofReal (w e)) k e) n
    rw [SimpleFunc.iSup_eapprox_apply hm.ennreal_ofReal] at hh
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal (hw e))
  lim e := by
    have hh := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
      (SimpleFunc.tendsto_eapprox hm.ennreal_ofReal e)
    rw [ENNReal.toReal_ofReal (hw e)] at hh
    exact hh

variable {w : ℝ → ℝ} {ν : Measure ℝ} {d : ℕ} {X : ℝ → Spectrum}

lemma Scales.limit (s : Scales w) (hi : Integrable w ν) (p : Test) (r : Profile) :
    Tendsto (fun n => ∫ e, weightedLimit p r (s.s n e) e ∂ν) atTop
      (𝓝 (∫ e, weightedLimit p r (w e) e ∂ν)) := by
  apply tendsto_integral_filter_of_dominated_convergence w
    (.of_forall fun n => (weightedLimit_measurable p r (s.s n).measurable).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun e =>
      (weightedLimit_bound _ _ _ _ (s.pos n e)).trans (s.le n e)) hi
  refine .of_forall fun e => ?_
  by_cases he : w e = 0
  · have hs : ∀ n, s.s n e = 0 := fun n => le_antisymm ((s.le n e).trans_eq he) (s.pos n e)
    simp [hs, he, weightedLimit]
  exact (s.lim e).mul (((((s.lim e).inv₀ he).mul_const p.mass).mul_const (r.r e)).neg.rexp)


lemma Scales.close (s : Scales w) (hm : Measurable w) (hw : ∀ e, 0 ≤ w e)
    (hi : Integrable w ν) (hν : ν ≤ volume) (p : Test) (hb : BoundedMass d X)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
    |(∫ e, weightedTest p (X h) (h^d) (w e) e ∂ν) -
      ∫ e, weightedTest p (X h) (h^d) (s.s n e) e ∂ν| < t := by
  obtain ⟨M, hM, hB⟩ := hb
  let L := (atTop : Filter ℕ) ×ˢ (𝓝[>] (0:ℝ))
  let C := ∫ x : ℝ, kernel x
  have hc : 0 ≤ C := integral_nonneg fun x => (kernel_pos _).le
  let δ := (t/2)/(M*C+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ*(M*C+1) = t/2 := div_mul_cancel₀ _ (by positivity)
  let a := fun h e => weightedTest p (X h) (h^d) (w e) e
  let b := fun (x : ℕ × ℝ) e => weightedTest p (X x.2) (x.2^d) (s.s x.1 e) e
  let g := fun (h : ℝ) e => δ * envelope (X h) (h^d) e
  let z := fun (x : ℕ × ℝ) e => max (|a x.2 e - b x e| - g x.2 e) 0
  have ha (h : ℝ) : Integrable (a h) ν := hi.mono'
    (weightedTest_measurable p _ _ hm).aestronglyMeasurable
    (.of_forall fun e => weightedTest_bound _ _ _ _ _ (hw e))
  have hb' (x : ℕ × ℝ) : Integrable (b x) ν := hi.mono'
    (weightedTest_measurable p _ _ (s.s x.1).measurable).aestronglyMeasurable
    (.of_forall fun e => (weightedTest_bound _ _ _ _ _ (s.pos x.1 e)).trans (s.le x.1 e))
  have hg (h : ℝ) (hh : 0 < h) : Integrable (g h) ν :=
    ((envelope_integrable (X h) (pow_pos hh d)).mono_measure hν).const_mul δ
  have zi (x : ℕ × ℝ) (hh : 0 < x.2) : Integrable (z x) ν :=
    (((ha x.2).sub (hb' x)).abs.sub (hg _ hh)).sup (integrable_zero _ _ _)
  have hp : ∀ᶠ x in L, 0 < x.2 :=
    tendsto_snd.eventually (eventually_mem_nhdsWithin)

  have hu : ∀ x e, ‖z x e‖ ≤ w e + w e := by
    intro x e
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ z x e from le_max_right _ _)]
    refine max_le ((sub_le_self _ (mul_nonneg hd.le (envelope_nonneg _ _ _))).trans ?_)
      (add_nonneg (hw e) (hw e))
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (weightedTest_bound _ _ _ _ _ (hw e))
      ((weightedTest_bound _ _ _ _ _ (s.pos x.1 e)).trans (s.le x.1 e)))
  have hz : Tendsto (fun x => ∫ e, z x e ∂ν) L (𝓝 0) := by
    have hl : ∀ᵐ e ∂ν, Tendsto (fun x => z x e) L (𝓝 0) := by
      refine .of_forall fun e => ?_
      have ht' : Tendsto (fun x : ℕ × ℝ => |w e - s.s x.1 e|) L (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := w e) |>.sub ((s.lim e).comp
          (show Tendsto Prod.fst L atTop from tendsto_fst))).abs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds ht' (.of_forall fun _ => le_max_right _ _) ?_
      filter_upwards [tendsto_fst.eventually
        (eventually_close_weighted p e (s.lim e) (hw e) hd)] with x hx
      exact max_le (sub_le_iff_le_add.mpr (hx _ _)) (abs_nonneg _)
    simpa using tendsto_integral_filter_of_dominated_convergence
      (μ := ν) (F := z) (f := fun _ => (0 : ℝ)) (fun e => w e + w e)
      (hp.mono fun x hx => (zi x hx).aestronglyMeasurable)
      (.of_forall fun x => .of_forall (hu x)) (hi.add hi) hl
  obtain ⟨pa,hpa,pb,hpb,he⟩ := eventually_prod_iff.mp
    (hz.eventually (gt_mem_nhds (half_pos ht)))
  filter_upwards [hpa] with n hn
  filter_upwards [hpb, self_mem_nhdsWithin, hB] with h hh hpos hsize
  change 0 < h at hpos
  have hz' : (∫ e, z (n,h) e ∂ν) < t/2 := he hn hh
  have hg' : (∫ e, g h e ∂ν) < t/2 := by
    have hh' := integral_mono_measure hν
      (.of_forall fun _ => envelope_nonneg _ _ _) (envelope_integrable (X h) (pow_pos hpos d))
    rw [envelope_integral (X h) (pow_pos hpos d)] at hh'
    unfold g
    rw [integral_const_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hh'.trans (mul_le_mul_of_nonneg_right hsize hc)) hd.le)
    linarith
  change |(∫ e, a h e ∂ν) - ∫ e, b (n,h) e ∂ν| < t
  rw [← integral_sub (ha h) (hb' (n,h))]
  apply lt_of_le_of_lt abs_integral_le_integral_abs
  apply lt_of_le_of_lt (integral_mono ((ha h).sub (hb' (n,h))).abs
    ((zi (n,h) hpos).add (hg h hpos)) (fun e => sub_le_iff_le_add.mp (le_max_left _ _)))
  simp only [Pi.add_apply, integral_add (zi (n,h) hpos) (hg h hpos)]
  linarith


/-- The locally rescaled statistic has a limit even at unbounded densities. -/
theorem SetLaw.weighted [IsFiniteMeasure ν] {r : Profile}
    (H : SetLaw d X r ν) (hν : ν ≤ volume) (p : Test) (hb : BoundedMass d X)
    (hm : Measurable w) (hw : ∀ e, 0 ≤ w e) (hi : Integrable w ν) :
    Tendsto (fun h => ∫ e, weightedTest p (X h) (h^d) (w e) e ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ e, weightedLimit p r (w e) e ∂ν)) := by
  let s := Scales.approx hm hw
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨n,hs,hl⟩ := ((s.close hm hw hi hν p hb h3).and
    (Metric.tendsto_nhds.mp (s.limit hi p r) _ h3)).exists
  filter_upwards [hs, Metric.tendsto_nhds.mp
    (H.simple p (s.s n) (s.pos n)) _ h3] with h hh ht
  rw [← Real.dist_eq] at hh
  exact lt_of_le_of_lt (dist_triangle4 _ _ _ _)
    ((add_lt_add (add_lt_add hh ht) hl).trans_eq (by ring))

end BerryTabor
