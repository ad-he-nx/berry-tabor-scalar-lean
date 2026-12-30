module

public import BerryTabor.RephaseJacobian
public import BerryTabor.UnityFactors

@[expose] public section


/-! # The angular deck correction in a single state -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate RealInnerProductSpace
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive} {i j : ι} {a b : Cover D} {t s : ℝ}
    {L : Calibration.Configurations.Piece c S i a t} {R : Calibration.Configurations.Piece c S j b s}

theorem adjusted_state (T : E d × E d → ℝ) (s : ℝ) (A : Input d → ℂ) (k : Label d)
    {h : ℝ} (hh : 0 < h) {J : E d} (hj : c.sampled J h) (x : E d) :
    state T s A h J x = (c.lift.holonomy k : ℂ)⁻¹ *
      state (PhaseBridge.adjusted T (latticeMap d k) 0) s A h J x := by
  have hc := (eq_inv_of_mul_eq_one_left (c.cancel k hh hj))
  rw [← hc,state,state,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have he : phase T s (x,z,J) =
      (⟪J,latticeMap d k⟫ + 0) + phase (PhaseBridge.adjusted T (latticeMap d k) 0) s (x,z,J) := by
    simp only [phase,PhaseBridge.adjusted]
    ring
  rw [Left.wave,Left.wave,he,Left.character,mul_left_comm]
  rfl

theorem unit_cancel (T : Pair L R) :
    (c.lift.holonomy T.k : ℂ)⁻¹ *
      (signatureFactor (C.q i) (C.p i) (C.q j) (C.p j) s t T.x.val : ℂ) *
      (R.unit : ℂ) = (L.unit : ℂ) := by
  have hm := T.overlap.multiplier_cancel (c.common T.x)
  have hl : (L.unit : ℂ) * conj (L.unit : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
  have hr : (R.unit : ℂ) =
      (L.unit : ℂ) * (T.overlap.multiplier (c.common T.x) * (c.lift.holonomy T.k : ℂ)) := by
    rw [← T.weight_identity,← mul_assoc,hl,one_mul]
  change _ * (T.overlap.phaseCorrection : ℂ) * _ = _
  rw [hr]
  calc
    _ = (L.unit : ℂ) * (T.overlap.multiplier (c.common T.x) *
        (T.overlap.phaseCorrection : ℂ)) *
        ((c.lift.holonomy T.k : ℂ)⁻¹ * (c.lift.holonomy T.k : ℂ)) := by ac_rfl
    _ = _ := by rw [hm,inv_mul_cancel₀ (Circle.coe_ne_zero _),mul_one,mul_one]

theorem scalar_cancel {r u v s t : ℝ} (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (hs : 0 < s) (ht : 0 < t) :
    Real.sqrt (v / (r * u)) * Real.sqrt r * (Real.sqrt s * (Real.sqrt (s * v))⁻¹) =
      Real.sqrt t * (Real.sqrt (t * u))⁻¹ := by
  rw [Real.sqrt_div hv.le,Real.sqrt_mul hr.le,Real.sqrt_mul hs.le,Real.sqrt_mul ht.le]
  field_simp

end BerryTabor.Canonical.Transport.Rephase
