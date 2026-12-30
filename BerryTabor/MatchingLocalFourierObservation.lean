module

public import BerryTabor.MatchingLocalFourierOperator

@[expose] public section


/-! # Physical Hilbert test vectors as Euclidean observations -/


noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instStateReadoutCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instStateReadoutProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}


open IntegralActions (coord)
open Stationary (E Amp)
open scoped FourierTransform RealInnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {P : ℝ → Y →ₗ.[ℂ] Y} {q : ℝ → Point d → Angle d → ℂ}
    {I U : Vec d →L[ℂ] Y} {f : SquareCut (Angle d)}

open PhaseShift IntegralActions

def flatCell (o : Point d) := {x : Point d | ∀ i, x i ∈ Ioc (o i) (o i + 1)}

theorem flatCell_measurable (o : Point d) : MeasurableSet (flatCell o) :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

theorem cell_measurable (o : Point d) : MeasurableSet (cell o) :=
  (flatCell_measurable o).preimage (coord d).continuous.measurable

theorem cell_preserving (o : Point d) :
    MeasurePreserving torus (volume.restrict (cell o)) volume := by
  have hp : MeasurePreserving project (volume.restrict (flatCell o)) volume := by
    convert! measurePreserving_pi _ _ (fun i => AddCircle.measurePreserving_mk 1 (o i)) using 1
    · convert! Measure.restrict_pi_pi (fun i => volume) (fun i => Ioc (o i) (o i+1))
      grind [flatCell]
    · simp [volume,AddCircle.haarAddCircle]
  exact hp.comp ((PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage (flatCell_measurable o))

theorem cell_integral (g : Angle d → ℂ) (o : Point d) :
    (∫ t, g t) = ∫ x in cell o, g (torus x) := by
  rw [UnitAddTorus.integral_preimage g o]
  change (∫ x in flatCell o, g (project x)) = ∫ x in cell o, (g ∘ torus) x
  rw [← integral_indicator (cell_measurable o),
    ← integral_indicator (flatCell_measurable o),
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding ((cell o).indicator (g ∘ torus))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ flatCell o
  · rw [indicator_of_mem hx,indicator_of_mem
      (show (WithLp.toLp 2 x) ∈ cell o from hx)]
    rfl
  rw [indicator_of_notMem hx,indicator_of_notMem
    (show (WithLp.toLp 2 x) ∉ cell o from hx)]

variable [CompleteSpace Y]

def observed (I : Vec d →L[ℂ] Y) (o : Point d) (r : ℝ → ℂ) (h : ℝ) (y : Y) :=
  (cell o).indicator (fun x => r h * inner ℂ ((I.adjoint y : Vec d) (torus x)) 1)

theorem observed_good (I : Vec d →L[ℂ] Y) (o : Point d) (r : ℝ → ℂ) (h : ℝ) (y : Y) :
    Integrable (observed I o r h y) := by
  apply (integrable_indicator_iff (cell_measurable o)).mpr
  have hv : Integrable (⇑(I.adjoint y)) := (Lp.memLp _).integrable (by norm_num)
  exact ((cell_preserving o).integrable_comp_of_integrable hv).inner_const (1:ℂ)
    |>.const_mul (r h)

theorem observed_inner {o : Point d} {v : C(Angle d,ℂ)} {u : E d → ℂ}
    (hv : ∀ t, v t = u (rep o t)) (r : ℝ → ℂ) (h : ℝ) (y : Y) :
    inner ℂ y (r h • I (chartVector o u)) = ∫ x, observed I o r h y x * u x := by
  rw [inner_smul_right,← ContinuousLinearMap.adjoint_inner_left,chartVector_eq hv,L2.inner_def]
  have he : (∫ t, inner ℂ ((I.adjoint y : Vec d) t) (vector v t)) =
      ∫ t, inner ℂ ((I.adjoint y : Vec d) t) (v t) := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume v] with t ht
    rw [vector,ht]
  rw [he,cell_integral _ o,← integral_indicator (cell_measurable o),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ cell o
  · rw [observed,indicator_of_mem hx,indicator_of_mem hx,hv,rep_torus hx]
    simp only [RCLike.inner_apply']
    ring
  rw [observed,indicator_of_notMem hx,indicator_of_notMem hx,zero_mul,mul_zero]

end BerryTabor.Toroidal.FourierLocal
