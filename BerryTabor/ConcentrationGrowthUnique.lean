module

public import BerryTabor.ConcentrationGrowthOperator

@[expose] public section


/-!
# Uniqueness from the Fourier matrix on trigonometric polynomials

For a relative perturbation of a real diagonal multiplier, the adjoint
identity on the original basis extends to the full multiplier domain.
This lets us express the final result intrinsically, without choosing
a particular realization of the operator or a particular growth weight.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching

variable {ι F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (b : HilbertBasis ι ℂ F) (q : ι → ℝ) (c : ℝ) (B : F →L[ℂ] F)

/-- Testing against the basis is enough for the weak adjoint equation. -/
theorem relative_basis_adjoint {x y : F}
    (ht : ∀ i, inner ℂ ((q i : ℂ) • b i + ((q i+c : ℝ):ℂ) • B (b i)) x = inner ℂ (b i) y)
    (z : (relativeSum b q c B).domain) :
    inner ℂ (relativeSum b q c B z) x = inner ℂ (z : F) y := by
  let u := x + ContinuousLinearMap.adjoint B x
  let v := y + (c : ℂ) • x
  have he (i : ι) : ((q i+c : ℝ) : ℂ) * inner ℂ (b i) u = inner ℂ (b i) v := by
    dsimp only [u,v]
    rw [inner_add_right,ContinuousLinearMap.adjoint_inner_right,inner_add_right,inner_smul_right,
      ← ht,inner_add_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,Complex.conj_ofReal,
      Complex.ofReal_add]
    ring
  have hx : inner ℂ (weighted b q c z) u = inner ℂ (z : F) v := by
    rw [← b.tsum_inner_mul_inner,← b.tsum_inner_mul_inner (z : F)]
    refine tsum_congr fun i => ?_
    erw [weighted_coeff_left,mul_comm _ (inner ℂ (z:F) (b i)),mul_assoc,he]
  apply add_right_cancel (b := inner ℂ ((c:ℂ) • (z:F)) x)
  rw [← inner_add_left,relative_shift,inner_add_left,← ContinuousLinearMap.adjoint_inner_right,
    ← inner_add_right]
  change inner ℂ (weighted b q c z) u = _
  rw [hx,inner_add_right,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem transport_relative_unique (U : G ≃ₗᵢ[ℂ] F)
    (hs : IsSelfAdjoint (transport U (relativeSum b q c B)))
    (P : G →ₗ.[ℂ] G) (hp : IsSelfAdjoint P)
    (hm : ∀ i, ∃ z : P.domain, U (z:G) = b i ∧ U (P z) =
      (q i : ℂ) • b i + ((q i+c : ℝ):ℂ) • B (b i)) :
    P = transport U (relativeSum b q c B) := by
  have hh : P.IsFormalAdjoint P := by
    have h := LinearPMap.adjoint_isFormalAdjoint hp.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hp] at h
  have he : (transport U (relativeSum b q c B)).IsFormalAdjoint P := by
    intro x y
    rw [← U.inner_map_map (transport U _ x),← U.inner_map_map (x:G),transport_apply]
    apply relative_basis_adjoint
    intro i
    obtain ⟨z,hz,hz'⟩ := hm i
    rw [← hz',← hz,U.inner_map_map,U.inner_map_map,hh z y]
  have h₁ := he.le_adjoint hs.dense_domain
  have h₂ := he.symm.le_adjoint hp.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hs] at h₁
  rw [LinearPMap.isSelfAdjoint_def.mp hp] at h₂
  exact le_antisymm h₁ h₂

end BerryTabor.Toroidal
