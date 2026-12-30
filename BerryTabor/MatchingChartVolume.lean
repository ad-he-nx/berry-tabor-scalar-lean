module

public import BerryTabor.MatchingChartBoxes

@[expose] public section


/-!
# Lattice covolumes in integral coordinates

A single box computes the normalization constant of the transported
Haar measure. Its label bijection compares the two Weyl counts.
-/

noncomputable section

namespace BerryTabor.ChartModel.BoxCoordinates

open MeasureTheory Set Filter Topology
open Rare.Box (Point core core_volume)
open Rare.Box.UnitGrid (point mem_all profile)
open Batch (Frame)

variable {d m : ℕ} {V : PhaseBand} {r : Profile} {G : ChartModel d V r}
    {F : Fin m → Frame d} {L : ℝ} (X : BoxCoordinates G F L)

theorem volume_region (hL : 0 < L) (k : Fin m) :
    G.vol.real (G.charts.region (X.j k)) / ZLattice.covolume G.L G.vol = L^d := by
  have hw := Matching.tendsto_grid_fixed G.L G.vol (fun h => G.θ h (X.j k))
    (G.charts.compact _).measurableSet (G.charts.compact _).isBounded (G.charts.jordan (X.j k))
  rw [G.dim] at hw
  have hb := ((Rare.Box.UnitGrid.weyl (fun _ : Point d => 0)
    (fun t => Batch.shift (X.shifts (t*L)) k)).comp (div_tendsto_zero hL)).mul_const (L^d)
  rw [one_mul] at hb
  apply tendsto_nhds_unique hw
  apply hb.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Function.comp_apply,div_mul_cancel₀ _ hL.ne',div_pow]
  rw [mul_right_comm,div_mul_cancel₀ _ (pow_ne_zero _ hL.ne')]
  change h ^ d * (Fintype.card ↥(Rare.Box.UnitGrid.all
    (h/L) (Batch.shift (X.shifts h) k)) : ℝ) = _
  rw [Fintype.card_congr (X.labels hL hh k),Fintype.card_coe]

theorem volume_preimage (hL : 0 < L) (k : Fin m) {S : Set (Point d)} (hs : MeasurableSet S) :
    G.vol.real (X.e ⁻¹' S) / ZLattice.covolume G.L G.vol = volume.real S := by
  have ht := Measure.isAddLeftInvariant_eq_smul (G.vol.map X.e) volume
  have he (A : Set (Point d)) (hA : MeasurableSet A) :
      G.vol.real (X.e ⁻¹' A) =
      ((G.vol.map X.e).addHaarScalarFactor volume : ℝ) * volume.real A := by
    calc
      _ = (G.vol.map X.e).real A := (map_measureReal_apply X.e.continuous.measurable hA).symm
      _ = _ := (congrArg (fun μ : Measure (Point d) => μ.real A) ht).trans
        (measureReal_nnreal_smul_apply _)
  have hc := he (core (F k).lo L) measurableSet_Icc
  have hr : X.e ⁻¹' core (F k).lo L = G.charts.region (X.j k) :=
    Set.ext fun x => (X.region k x).symm
  rw [hr,core_volume _ hL.le] at hc
  have hv := (div_eq_iff (ZLattice.covolume_ne_zero G.L G.vol)).mp (X.volume_region hL k)
  have hg := mul_right_cancel₀ (pow_ne_zero d hL.ne') ((hc.symm.trans hv).trans (mul_comm _ _))
  rw [he _ hs,hg,mul_comm, mul_div_cancel_right₀ _ (ZLattice.covolume_ne_zero G.L G.vol)]

theorem projection_local (hL : 0 < L) (k : Fin m)
    {f : Point d → ℝ} (hf : Measurable f)
    (he : EqOn f (X.normalized 0 k) (core 0 1))
    (hp : (volume.restrict (core 0 1)).map f =
      volume.withDensity fun x => ENNReal.ofReal ((profile f).r x))
    {s : Set ℝ} (hs : MeasurableSet s) :
    L^d * (∫ x in s, (profile f).r x) =
      G.vol.real (G.charts.region (X.j k) ∩ G.H 0 (X.j k) ⁻¹' s) /
        ZLattice.covolume G.L G.vol := by
  let A := f ⁻¹' s ∩ core 0 1
  let S := (F k).locate L ⁻¹' A
  have hm : MeasurableSet S :=
    ((F k).locate_smooth L).continuous.measurable ((hf hs).inter measurableSet_Icc)
  have he : X.e ⁻¹' S = G.charts.region (X.j k) ∩ G.H 0 (X.j k) ⁻¹' s := by
    ext x
    simp only [S,A,mem_preimage,mem_inter_iff,X.region]
    rw [and_comm]
    have hu := Set.ext_iff.mp ((F k).locate_preimage hL) (X.e x)
    refine (and_congr_left' hu).trans (and_congr_right fun hx => ?_)
    have ht := he ((F k).locate_inside hL hx)
    rw [ht,normalized,zero_mul,(F k).chart_locate hL,X.e.symm_apply_apply]
  have hv : S = (F k).chart L '' A := by
    ext x
    exact ⟨fun hx => ⟨_,hx,(F k).chart_locate hL x⟩,by
      rintro ⟨y,hy,rfl⟩
      exact show (F k).locate L ((F k).chart L y) ∈ A by rw [(F k).locate_chart hL]; exact hy⟩
  have hi : (∫ x in s, (profile f).r x) = volume.real A := by
    calc
      _ = ((volume.restrict (core 0 1)).map f).real s := by
        rw [hp,measureReal_def,withDensity_apply _ hs,integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall (profile _).nonneg) (profile _).measurable.aestronglyMeasurable]
      _ = volume.real A := by
        rw [map_measureReal_apply hf hs,measureReal_restrict_apply (hf hs)]
  rw [← he,X.volume_preimage hL k hm,hv,hi,measureReal_def,measureReal_def,
    (F k).volume_chart hL,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hL.le d)]

theorem projection_piece (hL : 0 < L) (k : Fin m)
    (hf : Measurable (X.normalized 0 k))
    (hp : (volume.restrict (core 0 1)).map (X.normalized 0 k) =
      volume.withDensity fun x => ENNReal.ofReal ((profile (X.normalized 0 k)).r x))
    {s : Set ℝ} (hs : MeasurableSet s) :
    L^d * (∫ x in s, (profile (X.normalized 0 k)).r x) =
      G.vol.real (G.charts.region (X.j k) ∩ G.H 0 (X.j k) ⁻¹' s) /
        ZLattice.covolume G.L G.vol :=
  X.projection_local hL k hf (fun _ _ => rfl) hp hs

end BerryTabor.ChartModel.BoxCoordinates
