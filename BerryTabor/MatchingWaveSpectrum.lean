module

public import BerryTabor.MatchingWaveGlobal
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section


/-!
# Band readout of a finite-rank self-adjoint operator

Diagonalize on a finite subspace containing the range and complete the
orthonormal vectors in the ambient space. The additional vectors have
eigenvalue zero. A band avoiding zero has a finite list of labels.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Set Filter Topology
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H}

def Reads (T : H →L[ℂ] H) (S : SpectralBand) : Prop :=
  ∃ b : HilbertBasis S.K ℂ H, ∀ k, T (b k) = (S.energy k : ℂ) • b k

/-- A finite-dimensional space containing the range is sufficient. -/
def FiniteRange (T : H →L[ℂ] H) : Prop :=
  ∃ Y : Submodule ℂ H, FiniteDimensional ℂ Y ∧ ∀ x, T x ∈ Y

theorem FiniteRange.reads (ht : FiniteRange T) (ha : IsSelfAdjoint T)
    {I : Set ℝ} (hi : 0 ∉ I) : ∃ S : SpectralBand, S.J = I ∧ Reads T S := by
  obtain ⟨Y,hY,hy⟩ := ht
  let A : Y →ₗ[ℂ] Y := T.toLinearMap.restrict (p := Y) (fun x _ => hy x)
  have hs : A.IsSymmetric := fun u v => ha.isSymmetric u v
  let N := Module.finrank ℂ Y
  let w := hs.eigenvectorBasis (show Module.finrank ℂ Y = N from rfl)
  let levels := hs.eigenvalues (show Module.finrank ℂ Y = N from rfl)
  let v : Fin N → H := fun i => w i
  have hv : Orthonormal ℂ v := w.orthonormal.comp_linearIsometry Y.subtypeₗᵢ
  have he (i : Fin N) : T (v i) = (levels i : ℂ) • v i :=
    congrArg (fun y : Y => (y : H)) (hs.apply_eigenvectorBasis rfl i)
  obtain ⟨s,b,hv',hb⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  let ι : Fin N → s := fun i => ⟨v i,hv' (mem_range_self _)⟩
  have hb' (i) : b (ι i) = v i := congrFun hb _
  let a (z : s) := if h : z ∈ range ι then levels h.choose else 0
  have ha' (z : s) : T (b z) = (a z : ℂ) • b z := by
    by_cases hz : z ∈ range ι
    · simp only [a,dite_eq_left hz]
      conv_lhs => rw [← hz.choose_spec,hb']
      conv_rhs => rhs; rw [← hz.choose_spec,hb']
      exact he _
    simp only [a,dite_eq_right hz,Complex.ofReal_zero,zero_smul]
    let y : Y := ⟨T (b z),hy _⟩
    suffices y = 0 from congrArg (fun x : Y => (x:H)) this
    apply w.repr.injective
    rw [map_zero]
    ext i
    rw [w.repr_apply_apply]
    change inner ℂ (v i) (T (b z)) = 0
    have hu : inner ℂ (v i) (b z) = 0 := by
      rw [← hb']
      exact b.orthonormal.inner_eq_zero
        (show ι i ≠ z from fun h => hz ⟨i,h⟩)
    erw [← ha.isSymmetric (v i) (b z),he,inner_smul_left,hu,mul_zero]
  have hfin : (a ⁻¹' I).Finite := by
    apply (finite_range ι).subset
    intro z hz
    by_contra hn
    exact hi ((show a z = 0 from dite_eq_right hn) ▸ (show a z ∈ I from hz))
  exact ⟨⟨s,a,I,hfin.toFinset,fun k => hfin.mem_toFinset⟩,rfl,b,ha'⟩

end BerryTabor.Toroidal
