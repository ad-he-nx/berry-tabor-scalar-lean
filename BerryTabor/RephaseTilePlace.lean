module

public import BerryTabor.RephaseTilePre

@[expose] public section


/-! # The inserted vector and its Euclidean representative -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal
attribute [local instance] tileCircle tileProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace Tile
variable (T : Tile P)


def place (z : Angle d → ℂ) (u : M) : ℂ :=
  let C := P.chart T.i
  (C.wInv u : ℂ) * ((T.ρ.val (C.e u) : ℂ) * z (T.toChart u))

theorem place_out (z : Angle d → ℂ) {u : M}
    (hu : u ∉ (P.chart T.i).e.source) : T.place z u = 0 := by
  simp [place,VolumeChart.wInv,hu]

theorem place_center (z : Angle d → ℂ) {t : Angle d} (ht : t ∈ T.domain) :
    (T.amplitude t : ℂ) * T.place z (T.fromChart t) = z t := by
  have ha := T.rep_mem_iff.mpr ht
  have ha' := T.target ha
  have hn := Complex.ofReal_ne_zero.mpr ((P.chart T.i).positive _ ha').ne'
  simp only [place,T.inverse ht,(P.chart T.i).inv_mem (T.from_maps ht).1]
  simp only [
    T.amp_eq ht,fromChart,Function.comp_apply,(P.chart T.i).e.right_inv ha',
    T.one _ ha,Complex.ofReal_one,one_mul,Complex.ofReal_inv]
  rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]

variable [BorelSpace M]
variable [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : P.Smooth b) (hv : P.PhaseVolume μ)

omit [BorelSpace X] in
theorem insert_ae {u : Vec d} {z : Angle d → ℂ} (hu : u =ᵐ[volume] z) :
    T.insert h hv u =ᵐ[m] T.place z := by
  filter_upwards [(P.raw T.i).insert_apply (T.pre u),
    (P.raw T.i).inverse.ae_local (T.pre_ae hu)] with x he hx
  rw [insert,ContinuousLinearMap.comp_apply,he]
  by_cases hn : (P.raw T.i).inverse.amplitude x = 0
  · have hh : (P.chart T.i).wInv x = 0 := hn
    simp [hn,place,hh]
  rw [hx hn]
  change ((1:ℝ):ℂ) * _ = _
  rw [Complex.ofReal_one,one_mul]
  rfl

omit [BorelSpace X] in
theorem insert_basis (n : Rare.Box.Label d) :
    T.insert h hv (mFourierBasis n) =
      (P.raw T.i).insert ((T.ρ.wave (FourierLocal.momentum 1 n)).toLp 2) := by
  rw [insert,ContinuousLinearMap.comp_apply]
  apply congrArg (P.raw T.i).insert
  apply Lp.ext
  rw [coe_mFourierBasis]
  filter_upwards [T.pre_ae (coeFn_mFourierLp 2 n),
    (T.ρ.wave (FourierLocal.momentum 1 n)).coeFn_toLp (p := 2) (by norm_num)] with x hx he
  change T.pre (mFourierLp 2 n) x = _
  rw [hx,he,Plane.Cut.wave_eq,character,Bilinear.oscillation]
  congr 2
  push_cast
  ring


end Tile
end BerryTabor.Canonical.Unity

