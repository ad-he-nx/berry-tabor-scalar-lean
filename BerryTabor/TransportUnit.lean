module

public import BerryTabor.TransverseSeries
public import BerryTabor.MatchingLocalFourierObservation

@[expose] public section


/-! # The constant Gram mode from a partition on the angular torus -/
noncomputable section
namespace BerryTabor.Canonical.Transport.AngularOutput
open MeasureTheory Set Filter Topology Stationary Toroidal UnitAddTorus IntegralActions
open Toroidal.Angular
open Rare.Box (Label)
open scoped ContDiff FourierTransform RealInnerProductSpace

local instance instTransportUnitSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instTransportUnitProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n : ℕ}

theorem cell_formula (B : AngularOutput d) (x : E d) (o : Rare.Box.Point d)
    (v : Angle d → ℂ) (hv : ∀ t, B.b ((0,x,x),t) =
      (FourierLocal.cell o).indicator (v ∘ FourierLocal.torus) t)
    (w : Label d) : B.coefficients 0 () x (integerAction d w) = mFourierCoeff v w := by
  have hm : FourierLocal.momentum 1 (-w) = -(integerAction d w : E d) := by
    apply (coord d).injective
    rw [map_neg,integerAction_coord]
    funext i
    change FourierLocal.momentum 1 (-w) i = -(w i:ℝ)
    simp [FourierLocal.momentum_apply]
  rw [B.leading,SchwartzMap.fourier_coe,Real.fourier_eq',mFourierCoeff,
    FourierLocal.cell_integral _ o,← integral_indicator (FourierLocal.cell_measurable o)]
  apply integral_congr_ae
  filter_upwards with t
  change _ • B.b ((0,x,x),t) = _
  rw [hv]
  by_cases ht : t ∈ FourierLocal.cell o
  · rw [indicator_of_mem ht,indicator_of_mem ht,Function.comp_apply,FourierLocal.character,hm,
      inner_neg_right]
    congr 2
    push_cast
    ring
  rw [indicator_of_notMem ht,indicator_of_notMem ht,smul_zero]

theorem combine_coeff (B : Fin n → AngularOutput d) (x : E d) (w : Label d) :
    (combine B).coefficients 0 () x (integerAction d w) =
      ∑ i, (B i).coefficients 0 () x (integerAction d w) := by
  simp_rw [leading,SchwartzMap.fourier_coe,Real.fourier_eq']
  let c (t : E d) := Complex.exp ((↑(-2 * Real.pi * ⟪t,(integerAction d w : E d)⟫ : ℝ)) * Complex.I)
  have hc : Continuous c := by unfold c; fun_prop
  have hi (i : Fin n) : Integrable (fun t => c t • (B i).b ((0,x,x),t)) := by
    apply (hc.smul ((B i).smooth.continuous.comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    exact (Morse.compact_slice (B i).compact (0,x,x)).smul_left
  change (∫ t, c t • ∑ i, (B i).b ((0,x,x),t)) =
    ∑ i, ∫ t, c t • (B i).b ((0,x,x),t)
  simp_rw [Finset.smul_sum]
  exact integral_finsetSum _ fun i _ => hi i

theorem unit (B : Fin n → AngularOutput d) (x : E d)
    (o : Fin n → Rare.Box.Point d) (v : Fin n → C(Angle d,ℂ))
    (hv : ∀ i t, (B i).b ((0,x,x),t) =
      (FourierLocal.cell (o i)).indicator ((v i) ∘ FourierLocal.torus) t)
    (hone : ∀ t, ∑ i, v i t = 1) :
    (combine B).coefficients 0 () x = modes (1 : Space d → Angle d → ℝ) () x := by
  funext k
  obtain ⟨w,rfl⟩ := (integerAction d).surjective k
  rw [combine_coeff,modes_apply,label_integerAction]
  simp_rw [fun i => (B i).cell_formula x (o i) (v i) (hv i) w,mFourierCoeff]
  have hi (i) : Integrable (fun t => mFourier (-w) t • v i t) :=
    ((mFourier (-w)).continuous.smul (v i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with t
  rw [← Finset.smul_sum,hone]
  simp

end BerryTabor.Canonical.Transport.AngularOutput
