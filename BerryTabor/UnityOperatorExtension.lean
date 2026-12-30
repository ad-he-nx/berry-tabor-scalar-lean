module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section


/-!
# Bounded errors on a test subspace

An estimate in the ambient Hilbert norm yields an operator on the full
Hilbert space, with the same bound, even if the tests are not dense.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Topology Set

theorem hilbert_extension {V E F : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (e : V →ₗ[ℂ] E) (g : V →ₗ[ℂ] F) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ v, ‖g v‖ ≤ C * ‖e v‖) :
    ∃ R : E →L[ℂ] F, ‖R‖ ≤ C ∧ ∀ v, R (e v) = g v := by
  let S := (LinearMap.range e).topologicalClosure
  let : CompleteSpace S := (LinearMap.range e).isClosed_topologicalClosure.completeSpace_coe
  let L : V →ₗ[ℂ] S :=
    LinearMap.codRestrict S e fun v =>
      (LinearMap.range e).le_topologicalClosure (LinearMap.mem_range_self _ v)
  have he : DenseRange L := by
    intro x
    rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
    change (x:E) ∈ closure (Subtype.val '' range L)
    refine closure_mono ?_ (show (x:E) ∈ closure (↑(LinearMap.range e) : Set E) from x.property)
    rintro y ⟨v,rfl⟩
    exact ⟨L v,mem_range_self v,rfl⟩
  let B := g.extendOfNorm L
  let A := S.orthogonalProjectionOnto
  have hb : ∀ x : S, ‖B x‖ ≤ C * ‖x‖ :=
    LinearMap.norm_extendOfNorm_apply_le he C hg
  refine ⟨B.comp A,ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_),fun v => ?_⟩
  · exact (hb (A x)).trans (mul_le_mul_of_nonneg_left
      (S.norm_orthogonalProjectionOnto_apply_le x) hC)
  · change B (S.orthogonalProjectionOnto ↑(L v)) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact LinearMap.extendOfNorm_eq he ⟨C,hg⟩ v

end BerryTabor.Canonical.Unity
