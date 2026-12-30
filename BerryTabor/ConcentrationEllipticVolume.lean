module

public import BerryTabor.ConcentrationElliptic
public import BerryTabor.RarePhase

@[expose] public section


/-!
# Absolute phase volumes before and after the energy shift

Every physical sublevel up to b agrees exactly with its compactified
counterpart at the shifted energy. Both the endpoints of the origin law
and each observed unfolded level are unchanged.
-/

noncomputable section

namespace BerryTabor.Compactification

open Filter MeasureTheory Set Topology
open Rare.Box (Point)
open Batch (FunctionSpace)

variable {d c r : ℕ} {a b : ℝ} {H : FunctionSpace d}
    (V : PhaseWindow volume H.val a b) (hb : b < c)
    (h : H.val ⁻¹' Iic c ⊆ Metric.ball 0 r)

include hb h in
theorem level_le {x : Point d} :
    (cut c r H).val x ≤ b-c ↔ H.val x ≤ b := by
  by_cases hx : x ∈ Metric.ball 0 r
  · rw [cut_eq _ _ _ hx,sub_le_sub_iff_right]
  exact iff_of_false (not_le_of_gt ((sub_neg.mpr hb).trans_le (cut_nonneg h hx)))
    (fun hx' => hx (h (hx'.trans hb.le)))

include hb h in
theorem band_eq : (cut c r H).val ⁻¹' Icc (a-c) (b-c) = H.val ⁻¹' Icc a b := by
  ext x
  simp only [mem_preimage,mem_Icc,level_le hb h]
  by_cases hx : H.val x ≤ b
  · rw [cut_eq _ _ _ (h (hx.trans hb.le)),sub_le_sub_iff_right]
  simp [hx]

include hb h in
theorem sublevel : phaseSublevel volume (cut c r H).val (b-c) =
    phaseSublevel volume H.val b := by
  have he : (cut c r H).val ⁻¹' Iic (b-c) = H.val ⁻¹' Iic b := by
    ext x
    exact level_le hb h
  rw [phaseSublevel,phaseSublevel,he]

include V hb h in
theorem window : PhaseWindow volume (cut c r H).val (a-c) (b-c) where
  measurable := (cut c r H).smooth.continuous.measurable
  ab := sub_le_sub_right V.ab _
  finite := by rw [band_eq hb h]; exact V.finite
  positive := by rw [band_eq hb h]; exact V.positive
  below := by
    refine measure_ne_top_of_subset ?_ V.below
    intro x hx
    have hl : (cut c r H).val x < a-c := hx
    have he := (level_le (V.ab.trans_lt hb) h (x := x)).mp hl.le
    rw [cut_eq _ _ _ (h (he.trans (V.ab.trans hb.le))),sub_lt_sub_iff_right] at hl
    exact hl

def shifted (X : Spectrum) (c : ℕ) : Spectrum :=
  ⟨X.Label,X.finite,fun i => X.level i - c⟩

theorem shifted_multiplicity (X : Spectrum) (c : ℕ) (t : ℝ) :
    (shifted X c).multiplicity t = X.multiplicity (t + c) := by
  classical
  change (Finset.univ.filter (fun i => X.level i - c = t)).card =
    (Finset.univ.filter (fun i => X.level i = t+c)).card
  apply congrArg Finset.card
  ext i
  simp [sub_eq_iff_eq_add]

theorem absolute_eq (hν : V.band.ν ≪ volume) (hν' : (window V hb h).band.ν ≪ volume)
    {X Y : Spectrum} (hx : ∀ i, X.level i ∈ Icc a b)
    (hmult : ∀ t, X.multiplicity t = Y.multiplicity (t-c)) (ε : ℝ) :
    V.absoluteLaw hν X ε = (window V hb h).absoluteLaw hν' Y ε := by
  have he : ∀ t, (shifted X c).multiplicity t = Y.multiplicity t := by
    intro t
    rw [shifted_multiplicity,hmult,add_sub_cancel_right]
  have ht : Counting.translate X (phaseSublevel volume H.val) ε =
      Counting.translate Y (phaseSublevel volume (cut c r H).val) ε := by
    rw [← Counting.translate_eq he]
    funext y
    have hh : (fun i => (phaseSublevel volume H.val (X.level i) - y) / ε) =
        fun i => (phaseSublevel volume (cut c r H).val (X.level i - c) - y) / ε := by
      funext i
      rw [sublevel ((hx i).2.trans_lt hb) h]
    unfold Counting.translate
    exact (by simp only [hh]; rfl)
  have ho : (⟨uniformBand (phaseSublevel volume H.val a) (phaseSublevel volume H.val b),
      (Band.physical (V.sublevel_lt hν)).prob⟩ : ProbabilityMeasure ℝ) =
      ⟨uniformBand (phaseSublevel volume (cut c r H).val (a-c))
        (phaseSublevel volume (cut c r H).val (b-c)),
        (Band.physical ((window V hb h).sublevel_lt hν')).prob⟩ := by
    refine Subtype.ext ?_
    change uniformBand _ _ = uniformBand _ _
    rw [sublevel hb h,sublevel (V.ab.trans_lt hb) h]
  unfold PhaseWindow.absoluteLaw
  rw [ht,ho]

theorem exists_radius (H : FunctionSpace d)
    (hH : ∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t)) (b R : ℝ) :
    ∃ c r : ℕ, b < c ∧ H.val ⁻¹' Iic c ⊆ Metric.ball 0 r ∧ R+1 < r := by
  obtain ⟨c,hc⟩ := exists_nat_gt b
  obtain ⟨s,hs⟩ := (hH c).subset_ball 0
  obtain ⟨r,hr⟩ := exists_nat_gt (max s (R+1))
  exact ⟨c,r,hc,hs.trans (Metric.ball_subset_ball ((le_max_left _ _).trans hr.le)),
    (le_max_right _ _).trans_lt hr⟩

include hb h in
theorem band_subset {W : Set (Point d)} (hw : H.val ⁻¹' Icc a b ⊆ W) :
    (cut c r H).val ⁻¹' Icc (a-c) (b-c) ⊆ W ∩ Metric.ball 0 r := by
  rw [band_eq hb h]
  exact fun _ hx => ⟨hw hx,h (hx.2.trans hb.le)⟩

theorem ac (hν' : (window V hb h).band.ν ≪ volume) : V.band.ν ≪ volume := by
  have he : V.band.ν = (window V hb h).band.ν.map (· + (c : ℝ)) := by
    change (volume.restrict (H.val ⁻¹' Icc a b)).map H.val =
      ((volume.restrict ((cut c r H).val ⁻¹' Icc (a-c) (b-c))).map
        (cut c r H).val).map (· + (c : ℝ))
    rw [Measure.map_map (measurable_id'.add_const _) (window V hb h).measurable,band_eq hb h]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (V.measurable measurableSet_Icc)] with x hx
    exact (by simp [cut_eq _ _ _ (h (hx.2.trans hb.le))])
  rw [he]
  simpa only [map_add_right_eq_self] using
    hν'.map (measurable_id'.add_const (c : ℝ))

end BerryTabor.Compactification

