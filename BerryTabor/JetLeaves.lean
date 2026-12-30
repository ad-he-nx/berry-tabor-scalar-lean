module

public import BerryTabor.UnityLeft
public import BerryTabor.RephaseActionChart

@[expose] public section


/-! # The action representative is smooth by the principal symbol identity -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Calibration Maslov Maslov.Geometry Transport Angular Division
open scoped Distributions ContDiff
variable {d n k : ℕ} {T : Type*}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I J : Type} {P : CotangentAtlas m d X I} {D O : Set (E d)}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
open Polar (forwardOrder)
open Calibration.Configurations
namespace LeftSymbols
variable (Z : LeftSymbols P Q H) (A : ActionCoordinates P D)


include Z in
theorem smooth_physical (i : I) (t : T) (w : E d × E d) (hw : w.1 ∈ (P.chart i).e.target) :
    ContDiffAt ℝ ∞ (H t ∘ P.physical i) w := by
  obtain ⟨ρ,hs,hh⟩ := Plane.cut_exists (isCompact_singleton (x := w.1))
    (P.chart i).e.open_target (singleton_subset_iff.mpr hw)
  let W : ChartWindow P := ⟨i,ρ,_,(P.chart i).e.open_target,hs,Subset.rfl⟩
  have ha : ContDiff ℝ ∞ (fun z : E d × E d => ((Z.σ W t).val (0,z)).re) :=
    Complex.reCLM.contDiff.comp ((Z.σ W t).smooth.comp (contDiff_const.prodMk contDiff_id))
  apply ha.contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (hh w.1 rfl)] with z hz
  have he := (Z.law W t).principal z (subset_closure (show ρ.val z.1 ≠ 0 from hz.trans_ne one_ne_zero))
  rw [he]
  rfl

include Z in
theorem smooth_energy (ho : IsOpen O) (ho' : O ⊆ D) {t : T} {e : E d → ℝ}
    (he : Leaves A.tube O (H t) e) : ContDiffOn ℝ ∞ e O := by
  intro x hx
  let a : Cover D := ⟨(0,x),mem_univ _,ho' hx⟩
  obtain ⟨i,hi⟩ := P.cover (A.base (projectBase a))
  have hh := A.canonical i a hi
  let f (z : E d) := ((0:E d),z)
  let g (z : E d) := (A.q i (f z),A.p i (f z))
  have hg : ContDiffAt ℝ ∞ g x :=
    (hh.1.prodMk hh.2.1).comp x (contDiff_const.prodMk contDiff_id).contDiffAt
  have hu : (g x).1 ∈ (P.chart i).e.target := by
    change A.q i a.val ∈ _
    rw [A.position]
    exact (P.chart i).e.map_source hi
  apply ContDiffAt.contDiffWithinAt
  apply ((Z.smooth_physical i t _ hu).comp x hg).congr_of_eventuallyEq
  have hf : Tendsto f (𝓝 x) (𝓝 a.val) := (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hf.eventually (ActionCoordinates.physical_near hi),ho.mem_nhds hx] with y hy hy'
  obtain ⟨h,h'⟩ := hy
  let b : Cover D := ⟨f y,h⟩
  change e y = H t (P.physical i (A.q i b.val,A.p i b.val))
  rw [A.position,A.momentum,ActionCoordinates.base,P.inverse _ _ h']
  exact (he y hy' _ ⟨projectBase b,rfl,rfl⟩).symm

end LeftSymbols
end BerryTabor.Canonical.Unity
