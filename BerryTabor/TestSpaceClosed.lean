module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section


/-!
# Completeness of the fixed-support test space

The sequence of all derivatives identifies the test space with a closed
subspace of a countable product of bounded continuous function spaces.
-/
noncomputable section
namespace BerryTabor.TestSpace
open Topology Filter Set ContDiffMapSupportedIn
open scoped Distributions ContDiff BoundedContinuousFunction
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : TopologicalSpace.Compacts E}

abbrev Derivs (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ∀ n : ℕ, E →ᵇ E [×n]→L[ℝ] F

def record : 𝓓_{K}(E,F) →L[ℝ] Derivs E F :=
  ContinuousLinearMap.pi (structureMapCLM ℝ ⊤)

theorem closed : IsClosed (Set.range (record (K := K) (F := F))) := by
  apply isClosed_of_closure_subset
  intro g hg
  obtain ⟨s,hs,hh⟩ := mem_closure_iff_seq_limit.mp hg
  choose v hv using hs
  have ht (i : ℕ) : TendstoUniformly (fun n => iteratedFDeriv ℝ i (v n)) (g i) atTop := by
    have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (tendsto_pi_nhds.mp hh i)
    simp only [← hv,record,ContinuousLinearMap.pi_apply,structureMapCLM_top_apply] at hu
    exact hu
  let f (x : E) := continuousMultilinearCurryFin0 ℝ E F (g 0 x)
  have he (i : ℕ) (x : E) :
      HasFDerivAt (g i)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => E) F (g (i+1) x)) x := by
    let T := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => E) F
    refine hasFDerivAt_of_tendstoUniformly
      (T.isometry.uniformContinuous.comp_tendstoUniformly (ht (i+1))) ?_ ((ht i).tendsto_at) x
    intro n y
    have hvn : ContDiff ℝ ∞ (v n) := (v n).contDiff
    have hd := (hvn.differentiable_iteratedFDeriv (m := i) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top i)) y).hasFDerivAt
    simpa only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,T,
      LinearIsometryEquiv.apply_symm_apply] using hd
  have heq (i : ℕ) : iteratedFDeriv ℝ i f = g i := by
    induction i with
    | zero =>
      funext x
      rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ E F).symm_apply_apply _
    | succ i ih =>
      rw [iteratedFDeriv_succ_eq_comp_left,ih]
      funext x
      rw [Function.comp_apply,(he i x).fderiv,LinearIsometryEquiv.symm_apply_apply]
  have hd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_continuous_differentiable]
    exact ⟨fun i _ => by rw [heq]; exact (g i).continuous,
      fun i _ => by rw [heq]; exact fun x => (he i x).differentiableAt⟩
  have hz : EqOn f 0 (K : Set E)ᶜ := by
    intro x hx
    have hx' (n : ℕ) : v n x = 0 := (v n).zero_on_compl hx
    have hl := (ht 0).tendsto_at x
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,hx',map_zero] at hl
    have h0 : g 0 x = 0 := tendsto_nhds_unique hl tendsto_const_nhds
    simp [f,h0]
  refine ⟨⟨f,hd,hz⟩,?_⟩
  funext i
  apply DFunLike.ext
  intro x
  simp only [record,ContinuousLinearMap.pi_apply,structureMapCLM_top_apply]
  exact congrFun (heq i) x

theorem complete [CompleteSpace F] : CompleteSpace 𝓓_{K}(E,F) :=
  (isUniformEmbedding_pi_structureMapCLM ℝ).toIsUniformInducing.completeSpace closed.isComplete

theorem embedding : IsClosedEmbedding (record (K := K) (F := F)) :=
  ⟨(isUniformEmbedding_pi_structureMapCLM ℝ).isEmbedding,closed⟩

theorem baire [CompleteSpace F] : BaireSpace 𝓓_{K}(E,F) := by
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Derivs E F) := by
    exact TopologicalSpace.IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable
  have := (embedding (K := K) (F := F)).IsCompletelyPseudoMetrizableSpace
  infer_instance

end BerryTabor.TestSpace
