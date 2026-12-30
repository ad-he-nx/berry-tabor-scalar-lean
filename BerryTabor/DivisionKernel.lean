module

public import BerryTabor.CanonicalAuxGain

@[expose] public section


/-!
# Division in a sheared phase with the transverse variables fixed

The configuration coordinate can be moved to make any prescribed
auxiliary gradient. Divide in that gradient at fixed h, and only then
divide the critical value in h. This order keeps the full projection
of the amplitude support to (h, auxiliary variable, action).
-/
noncomputable section
namespace BerryTabor.Canonical.Division
open Stationary MeasureTheory Filter Set Topology Critical
open scoped ContDiff

abbrev Domain (d : ℕ) := Param (d+d) d
abbrev Slice (d : ℕ) := ℝ × E d × E d

variable {d : ℕ} {S : E d × E d → ℝ} {t : ℝ} {a : Domain d → ℂ}
    {K : Set (Slice d)}

def row (p : Domain d) : Slice d := (p.1,(rearrange p.2).2)

theorem row_cont : Continuous (row (d := d)) := by
  unfold row rearrange
  fun_prop

def point (S : E d × E d → ℝ) (t : ℝ) (u : Coords d) (v : Fin d → ℝ) :=
  reset t (rearrange u) (v - gradient (exponent S t) u)

theorem point_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) :
    ContDiff ℝ ∞ (fun w : Coords d × (Fin d → ℝ) => point S t w.1 w.2) := by
  have hc : ContDiff ℝ ∞ (fun g : Fin d → ℝ => (WithLp.toLp 2 g : E d)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff
  have hg := gradient_smooth (exponent_smooth hs t)
  unfold point reset rearrange restore
  fun_prop

theorem point_same (S : E d × E d → ℝ) (t : ℝ) (u : Coords d) :
    point S t u (gradient (exponent S t) u) = u := by
  simp [point,reset,restore_rearrange]

theorem point_critical (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) (u : Coords d) :
    gradient (exponent S t) (point S t u 0) = 0 := by
  rw [point,shift_gradient hs ht,restore_rearrange]
  abel

theorem point_row (S : E d × E d → ℝ) (t : ℝ) (u : Coords d) (v : Fin d → ℝ) :
    (rearrange (point S t u v)).2 = (rearrange u).2 := by
  rw [point,reset,rearrange_restore]

def spatial (S : E d × E d → ℝ) (t : ℝ) (a : Domain d → ℂ)
    (w : Domain d × (Fin d → ℝ)) := a (w.1.1,point S t w.1.2 w.2)

def temporal (S : E d × E d → ℝ) (t : ℝ) (a : Domain d → ℂ)
    (w : Coords d × ℝ) := a (w.2,point S t w.1 0)

theorem spatial_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (spatial S t a) := by
  apply ha.comp (f := fun w : Domain d × (Fin d → ℝ) => (w.1.1,point S t w.1.2 w.2))
  apply ContDiff.prodMk (contDiff_fst.comp contDiff_fst)
  exact (point_smooth hs t).comp (f := fun w : Domain d × (Fin d → ℝ) => (w.1.2,w.2))
    (by fun_prop)

theorem temporal_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (temporal S t a) := by
  apply ha.comp (f := fun w : Coords d × ℝ => (w.2,point S t w.1 0))
  apply ContDiff.prodMk contDiff_snd
  exact (point_smooth hs t).comp (f := fun w : Coords d × ℝ => (w.1,0)) (by fun_prop)

def spaceCoeff (S : E d × E d → ℝ) (t : ℝ) (a : Domain d → ℂ)
    (p : Domain d) : (Fin d → ℝ) →L[ℝ] ℂ :=
  Hadamard.quotient (spatial S t a) (p,gradient (exponent S t) p.2)

def timeCoeff (S : E d × E d → ℝ) (t : ℝ) (a : Domain d → ℂ)
    (p : Domain d) : ℂ :=
  Hadamard.quotient (temporal S t a) (p.2,p.1) 1

theorem spaceCoeff_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (spaceCoeff S t a) :=
  (Hadamard.quotient_smooth (spatial_smooth hs t ha)).comp
    (contDiff_id.prodMk ((gradient_smooth (exponent_smooth hs t)).comp contDiff_snd))

theorem timeCoeff_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (timeCoeff S t a) :=
  ((Hadamard.quotient_smooth (temporal_smooth hs t ha)).comp
    (contDiff_snd.prodMk contDiff_fst)).clm_apply contDiff_const

theorem timeCoeff_eq (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) (ha : ContDiff ℝ ∞ a)
    (hz : ZeroOnCritical (exponent S t) a) (p : Domain d) :
    p.1 • timeCoeff S t a p = a (p.1,point S t p.2 0) := by
  rw [timeCoeff,← map_smul,smul_eq_mul,mul_one,Hadamard.quotient_eq (temporal_smooth hs t ha)]
  unfold temporal
  rw [hz _ (point_critical hs ht _),sub_zero]

theorem resolution (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) (ha : ContDiff ℝ ∞ a)
    (hz : ZeroOnCritical (exponent S t) a) (p : Domain d) :
    a p = p.1 • timeCoeff S t a p + ∑ i, gradient (exponent S t) p.2 i •
      (spaceCoeff S t a p) (Pi.single i 1) := by
  have he (v : Fin d → ℝ) : ∑ i, v i • (Pi.single i 1 : Fin d → ℝ) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [timeCoeff_eq hs ht ha hz]
  simp_rw [← map_smul,← map_sum,he,spaceCoeff,Hadamard.quotient_eq (spatial_smooth hs t ha)]
  simp [spatial,point_same]

end BerryTabor.Canonical.Division
