module

public import BerryTabor.MaslovSeries
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section


/-!
# Leading half-density for the mixed product

The Jacobian of the inverse mixed projection supplies the half-density.
Pulling the leading measure back to angle variables absorbs the
determinant ratio, leaving just the column normalization.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Stationary Filter Topology PhaseBridge
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem det_smooth : ContDiff ℝ ∞ (fun T : V →L[ℝ] V => T.det) := by
  let B := Module.finBasis ℝ V
  let M := (LinearMap.toMatrix B B).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  have he (T : V →L[ℝ] V) : T.det = (M T).det := (LinearMap.det_toMatrix B _).symm
  have hc (i j : Fin (Module.finrank ℝ V)) : ContDiff ℝ ∞ (fun T => M T i j) := by
    let L : (V →L[ℝ] V) →ₗ[ℝ] ℝ := {
      toFun := fun T => M T i j
      map_add' := by simp
      map_smul' := by simp }
    exact L.toContinuousLinearMap.contDiff
  simp only [he,Matrix.det_apply']
  exact ContDiff.sum (fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hc (σ i) i))

variable {d : ℕ} {a u : E d × E d} {s t : ℝ} {q p z : E d × E d → E d}
    {r : E d × E d → E d × E d}

/-- Input coordinate is a pair of mixed position and action. -/
def half (r : E d × E d → E d × E d) (u : E d × E d) : ℝ :=
  Real.sqrt |(fderiv ℝ r u).det|

theorem half_spec (h : InverseAt q p t r u) :
    0 < half r u ∧ ContDiffAt ℝ ∞ (half r) u ∧
    half r u ^ 2 * |(jac q p t (r u)).det| = 1 := by
  have hf := congrArg (fun M : (E d × E d) →L[ℝ] (E d × E d) => M.det) (right_inverse h)
  rw [det_comp] at hf
  have hi : (ContinuousLinearMap.id ℝ (E d × E d)).det = 1 := LinearMap.det_id
  rw [hi] at hf
  have hn := (mul_ne_zero_iff.mp (hf.trans_ne one_ne_zero)).2
  have hp := abs_pos.mpr hn
  refine ⟨Real.sqrt_pos.mpr hp,?_,?_⟩
  · exact (((det_smooth.contDiffAt.comp u
      (h.1.fderiv_right (m := ∞) (by simp))).abs hn).sqrt hp.ne')
  · rw [half,Real.sq_sqrt hp.le,mul_comm,← abs_mul,hf,abs_one]

theorem half_extension (G : Generator q p a t) :
    ∃ b : E d × E d → ℝ, ContDiff ℝ ∞ b ∧ b =ᶠ[𝓝 (project q p t a)] half G.z :=
  smooth_extension (G.target.mono fun _ h => (half_spec h.1).2.1)

private theorem half_identity {r a b A B T : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A)
    (h₁ : a^2 * A = 1) (h₂ : b^2 * B = 1) (he : r^2 * A = T * B) :
    r * a * b * A = Real.sqrt T := by
  have he' : (r * a * b * A)^2 = T := by
    calc
      _ = (r^2 * A) * (a^2 * A) * b^2 := by ring
      _ = T * (b^2 * B) := by rw [he,h₁]; ring
      _ = T := by rw [h₂,mul_one]
  rw [← he',Real.sqrt_sq (by positivity)]

theorem half_mixed (G : Generator q p a t) (H : Generator q p a s) :
    ∀ᶠ u in 𝓝 (project q p t a), ∀ ρ : ℝ, 0 < ρ →
      ρ^2 * |(jac q p t (G.z u)).det| = (s*t)^d * |(jac q p s (G.z u)).det| →
      ρ * half G.z u * half H.z ((center q p s (G.z u)).2,u.2) *
        |(jac q p t (G.z u)).det| = Real.sqrt ((s*t)^d) := by
  filter_upwards [section_data G H] with u hu ρ hρ he
  obtain ⟨ha,_,h₁⟩ := half_spec hu.1.1
  obtain ⟨hb,_,h₂⟩ := half_spec hu.2.1.self_of_nhds.1
  rw [hu.2.2] at h₂
  exact half_identity hρ ha hb (abs_nonneg _) h₁ h₂ he

end BerryTabor.Canonical.Maslov
