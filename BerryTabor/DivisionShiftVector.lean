module

public import BerryTabor.DivisionColumnShift

@[expose] public section


/-! # Exact equality of synthesized vectors and the translated column -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology MeasureTheory IntegralActions Symbol Toroidal Stationary
open PhaseShift
open Bilinear (split)
open scoped ContDiff

variable {d : ℕ} {S : E d × E d → ℝ} {a : Input d → ℂ}
    {D : Set (Space d)} {ψ : Space d → ℂ} {θ : Offset d} {h : ℝ}
    {t : ℝ} {q p : E d × E d → E d} {r : E d × E d}
    {G : Patch q p r t} {W : Window G} {C B : W.Column}

theorem wave_kernel (S : E d × E d → ℝ) (t : ℝ) (a : Input d → ℂ)
    (h : ℝ) (J x y : E d) :
    Left.wave (phase S t) a h (y,J) x = PhaseShift.kernel (columnPhase (split d) S t)
      (Observation.put a) h J ((split d).symm (x,y)) := by
  let w := (split d).symm (x,y)
  rw [PhaseShift.kernel,columnPhase,phase_unit,mul_comm (Bilinear.oscillation _ _)]
  change _ = Left.wave (phase S t) a h (((split d) w).2,J) ((split d) w).1
  rw [show (split d) w = (x,y) from (split d).apply_symm_apply _]

theorem put_lift (S : E d × E d → ℝ) (t : ℝ) (a : Input d → ℂ)
    (b : Polar.Factor D) (ψ : Space d → ℂ) :
    Observation.put (lift S t a b ψ) =
      cutShift (columnPhase (split d) S t) (Observation.put a) b ψ := by
  funext u
  change cutShift (columnPhase (split d) S t) (Observation.put a) b ψ ((unwrap d).symm (unwrap d u)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem wave_lift (hs : ContDiff ℝ ∞ S) (t : ℝ) (a : Input d → ℂ)
    (b : Polar.Factor D) (ψ : Space d → ℂ) (θ : Offset d) (hh : 0 < h)
    (n : lattice d) (x y : E d) :
    Left.wave (phase S t) (lift S t a b ψ) h (y,PhaseShift.point θ h n) x =
      ∑ k ∈ active b θ h n, PhaseShift.weight b ψ θ h n k *
        Left.wave (phase S t) a h (y,PhaseShift.point θ h (n+k)) x := by
  simp_rw [wave_kernel,put_lift,cutShift_kernel (columnPhase_smooth (split d) hs t) _ b ψ θ hh]

theorem state_lift (C : W.Column) (b : Polar.Factor D)
    (ψ : Space d → ℂ) (θ : Offset d) (hh : 0 < h)
    (n : lattice d) (x : E d) :
    state G.S t (lift G.S t C.a b ψ) h (PhaseShift.point θ h n) x =
      ∑ k ∈ active b θ h n, PhaseShift.weight b ψ θ h n k *
        state G.S t C.a h (PhaseShift.point θ h (n+k)) x := by
  unfold state
  simp_rw [wave_lift G.smooth _ _ _ _ θ hh]
  rw [integral_finsetSum _ (fun k _ => (C.integrable_wave _ _ _).const_mul _)]
  simp_rw [integral_const_mul]

theorem vector_lift (b : Polar.Factor D)
    (he : B.a = lift G.S t C.a b ψ) (θ : Offset d) (hh : 0 < h) (n : lattice d) :
    B.normalizedVector h (PhaseShift.point θ h n) =
      ∑ k ∈ active b θ h n, PhaseShift.weight b ψ θ h n k •
        C.normalizedVector h (PhaseShift.point θ h (n+k)) := by
  let s := active b θ h n
  let w := PhaseShift.weight b ψ θ h n
  let v (k) := C.normalizedVector h (PhaseShift.point θ h (n+k))
  apply Lp.ext
  filter_upwards [B.eval_ae h (PhaseShift.point θ h n),
    Lp.coeFn_fun_finsetSum s (fun k => w k • v k),
    (eventually_all_finset s).mpr (fun k _ => (Lp.coeFn_smul (w k) (v k)).and
      (C.eval_ae h (PhaseShift.point θ h (n+k))))] with x hx hs heq
  rw [hx,he,state_lift C b _ θ hh,Finset.mul_sum,hs]
  exact Finset.sum_congr rfl fun k hk => by
    rw [(heq k hk).1,Pi.smul_apply,show v k = C.normalizedVector h (PhaseShift.point θ h (n+k)) from rfl,(heq k hk).2,smul_eq_mul,mul_left_comm]

end BerryTabor.Canonical.Division
