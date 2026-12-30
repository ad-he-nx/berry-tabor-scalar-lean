module

public import BerryTabor.MatchingWaveResolvent

@[expose] public section


/-!
# Complete diagonalization of the unbounded sum

An injective compact symmetric resolvent supplies an orthogonal
decomposition. Its eigenvectors are in the domain of the original
operator. Compactness gives finiteness of the bounded windows.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set
open scoped Classical InnerProductSpace

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P : H →ₗ.[ℂ] H} {c : ℝ} {K : H →L[ℂ] H}

theorem Inverts.basis (h : Inverts P c K) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H) (q : ι → ℂ),
      ∀ i, K (b i) = q i • b i := by
  let Y := Module.End.eigenspace K.toLinearMap
  have hd (μ : ℂ) : FiniteDimensional ℂ (Y μ) := by
    by_cases hz : μ = 0
    · subst μ
      have hy : Y 0 = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        have he : K x = (0 : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
        rw [zero_smul] at he
        exact h.injective (he.trans (map_zero _).symm)
      rw [hy]
      infer_instance
    exact ContinuousLinearMap.finite_dimensional_eigenspace h.compact μ hz
  let w (μ : ℂ) := stdOrthonormalBasis ℂ (Y μ)
  let ι := Σ μ : ℂ, Fin (Module.finrank ℂ (Y μ))
  let v : ι → H := fun i => w i.1 i.2
  have hv : Orthonormal ℂ v :=
    h.symmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun μ => w μ) (fun μ => (w μ).orthonormal)
  have he : ⨆ μ, Y μ ≤ Submodule.span ℂ (range v) := by
    refine iSup_le fun μ x hx => ?_
    let y : Y μ := ⟨x,hx⟩
    change (Y μ).subtype y ∈ _
    rw [← (w μ).sum_repr y,map_sum]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ,j⟩,rfl⟩)
  have hh : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    exact (Submodule.orthogonal_le he).trans_eq
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot h.compact h.symmetric)
  refine ⟨ι,HilbertBasis.mkOfOrthogonalEqBot hv hh,fun i => i.1,fun i => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact Module.End.mem_eigenspace_iff.mp (w i.1 i.2).property

theorem Inverts.realBasis (h : Inverts P c K) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H) (q : ι → ℝ),
      ∀ i, ∃ hi : b i ∈ P.domain, P ⟨b i,hi⟩ = (q i : ℂ) • b i := by
  obtain ⟨ι,b,q,hb⟩ := h.basis
  refine ⟨ι,b,fun i => (q i).re⁻¹ - c, fun i => ?_⟩
  have he := hb i
  have hn : q i ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact b.orthonormal.ne_zero i (h.injective (he.trans (map_zero _).symm))
  have hr : ((q i).re : ℂ) = q i := by
    apply RCLike.conj_eq_iff_re.mp
    apply h.symmetric.conj_eigenvalue_eq_self
    apply Module.End.hasEigenvalue_iff.mpr
    intro hz
    have hv : b i ∈ Module.End.eigenspace K.toLinearMap (q i) :=
      Module.End.mem_eigenspace_iff.mpr he
    rw [hz] at hv
    exact b.orthonormal.ne_zero i hv
  have hy : K ((q i)⁻¹ • b i) = b i := by
    rw [map_smul,he,inv_smul_smul₀ hn]
  obtain ⟨hy',hh⟩ := h.right ((q i)⁻¹ • b i)
  rw [hy] at hy'
  refine ⟨hy',?_⟩
  have hsub : (⟨K ((q i)⁻¹ • b i),by rwa [hy]⟩ : P.domain) = ⟨b i,hy'⟩ := Subtype.ext hy
  rw [hsub,hy] at hh
  rw [Complex.ofReal_sub,Complex.ofReal_inv,hr,sub_smul]
  exact eq_sub_of_add_eq hh

end BerryTabor.Toroidal
