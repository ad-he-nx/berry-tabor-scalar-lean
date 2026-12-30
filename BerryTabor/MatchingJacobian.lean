module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


/-!
# Replacing one coordinate by the Hamiltonian

A nonzero directional derivative throughout a convex prism makes this
coordinate substitution one-to-one, by Rolle's theorem along the fibers.
The differential has trivial kernel. Compactness gives a uniform lower
bound on the Jacobian and hence a volume bound on all measurable slices.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter
open scoped ENNReal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : V → ℝ) (ℓ : V →L[ℝ] ℝ) (v : V)

/-- Replace coordinate ℓ by the energy H, preserving all transverse coordinates. -/
def replaceCoord (x : V) := x + (H x - ℓ x) • v

theorem replaceCoord_apply (hv : ℓ v = 1) (x : V) : ℓ (replaceCoord H ℓ v x) = H x := by
  simp [replaceCoord, hv]

theorem replaceCoord_injOn {s : Set V} (hs : Convex ℝ s) (hv : ℓ v = 1)
    (hH : ContDiff ℝ 1 H) (hreg : ∀ x ∈ s, fderiv ℝ H x v ≠ 0) :
    InjOn (replaceCoord H ℓ v) s := by
  intro x hx y hy he
  have he' : H x = H y := by simpa only [replaceCoord_apply H ℓ v hv] using congrArg ℓ he
  have hd : y - x = (ℓ y - ℓ x) • v := by
    unfold replaceCoord at he
    rw [he', sub_smul, sub_smul] at he
    rw [sub_smul]
    calc
      _ = y + (H y • v - ℓ y • v) - (x + (H y • v - ℓ x • v)) +
          (ℓ y • v - ℓ x • v) := by abel
      _ = _ := by rw [he, sub_self, zero_add]
  let g (t : ℝ) := x + t • (y - x)
  have hg (t : ℝ) : HasDerivAt g (y - x) t := by
    simpa [g] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
  have hfg (t : ℝ) : HasDerivAt (H ∘ g) (fderiv ℝ H (g t) (y - x)) t :=
    ((hH.differentiable one_ne_zero (g t)).hasFDerivAt).comp_hasDerivAt t (hg t)
  have hends : (H ∘ g) 0 = (H ∘ g) 1 := by simpa [g] using he'
  obtain ⟨t, ht, hz⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (hfg t).continuousAt).continuousOn
    hends (fun t _ => hfg t)
  have ht' : g t ∈ s := hs.add_smul_sub_mem hx hy (Ioo_subset_Icc_self ht)
  change fderiv ℝ H (g t) (y - x) = 0 at hz
  rw [hd, map_smul, smul_eq_mul] at hz
  rw [(mul_eq_zero.mp hz).resolve_right (hreg _ ht'), zero_smul] at hd
  exact (sub_eq_zero.mp hd).symm

theorem replaceCoord_deriv (hH : ContDiff ℝ 1 H) (x : V) :
    HasFDerivAt (replaceCoord H ℓ v)
      (ContinuousLinearMap.id ℝ V + (fderiv ℝ H x - ℓ).smulRight v) x :=
  (hasFDerivAt_id _).add (((hH.differentiable one_ne_zero x).hasFDerivAt.sub
    ℓ.hasFDerivAt).smul_const v)

variable [FiniteDimensional ℝ V]

theorem replaceCoord_nonsingular (hv : ℓ v = 1) (hH : ContDiff ℝ 1 H)
    (x : V) (hx : fderiv ℝ H x v ≠ 0) :
    (fderiv ℝ (replaceCoord H ℓ v) x).det ≠ 0 := by
  rw [(replaceCoord_deriv H ℓ v hH x).fderiv]
  let D := fderiv ℝ H x
  let T := ContinuousLinearMap.id ℝ V + (D - ℓ).smulRight v
  change LinearMap.det T.toLinearMap ≠ 0
  intro hz
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  change w + (D w - ℓ w) • v = 0 at hw
  have he : D w = 0 := by simpa [hv] using congrArg ℓ hw
  rw [he, zero_sub, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hw
  rw [hw, map_smul, smul_eq_mul] at he
  rw [hw, (mul_eq_zero.mp he).resolve_right hx, zero_smul]

variable [MeasurableSpace V] [BorelSpace V]

/-- Every measurable slice t of a regular compact convex region has
volume controlled by that of its image under the coordinate change. -/
theorem replaceCoord_volume (μ : Measure V) [μ.IsAddHaarMeasure] {s : Set V}
    (hs : IsCompact s) (hs' : Convex ℝ s) (hv : ℓ v = 1)
    (hH : ContDiff ℝ 1 H) (hreg : ∀ x ∈ s, fderiv ℝ H x v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ⊆ s, MeasurableSet t →
      ENNReal.ofReal c * μ t ≤ μ (replaceCoord H ℓ v '' t) := by
  rcases s.eq_empty_or_nonempty with h | h
  · subst s
    exact ⟨1, zero_lt_one, fun t ht _ => by simp [Set.eq_empty_of_subset_empty ht]⟩
  let F := replaceCoord H ℓ v
  have hF : ContDiff ℝ 1 F := contDiff_id.add
    ((hH.sub ℓ.contDiff).smul contDiff_const)
  have hd : Continuous (fun x => |(fderiv ℝ F x).det|) :=
    (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn h hd.continuousOn
  refine ⟨_, abs_pos.mpr (replaceCoord_nonsingular H ℓ v hv hH x (hreg x hx)), ?_⟩
  intro t ht hm
  rw [← setLIntegral_const]
  refine (setLIntegral_mono' hm (fun y hy => ENNReal.ofReal_le_ofReal (hmin (ht hy)))).trans ?_
  exact lintegral_abs_det_fderiv_le_addHaar_image μ hm
    (fun z _ => (hF.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    ((replaceCoord_injOn H ℓ v hs' hv hH hreg).mono ht)

end BerryTabor.Matching
