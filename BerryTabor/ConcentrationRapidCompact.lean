module

public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import BerryTabor.ConcentrationRapidStar
public import BerryTabor.MatchingWaveDiscrete

@[expose] public section


/-!
# Compact readout of the untruncated angular series

A norm limit of finite sections is compact. Its zero eigenspace can
have arbitrary dimension. On a closed band avoiding zero, compactness
bounds the number of orthonormal eigenvectors.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Filter Set Topology Symbol
open scoped Classical InnerProductSpace

section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K : H →L[ℂ] H}

theorem compact_basis (hk : IsCompactOperator K) (h : IsSelfAdjoint K) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H) (q : ι → ℝ),
      ∀ i, K (b i) = (q i : ℂ) • b i := by
  let Y := Module.End.eigenspace K.toLinearMap
  have hc (μ : ℂ) : CompleteSpace (Y μ) := (K.isClosed_eigenspace μ).completeSpace_coe
  choose s w _ using fun μ => exists_hilbertBasis ℂ (Y μ)
  let ι := Σ μ : ℂ, ↥(s μ)
  let v : ι → H := fun i => w i.1 i.2
  have hv : Orthonormal ℂ v :=
    h.isSymmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun μ => w μ) (fun μ => (w μ).orthonormal)
  let V := Submodule.span ℂ (range v)
  have he : ⨆ μ, Y μ ≤ V.topologicalClosure := by
    refine iSup_le fun μ x hx => ?_
    let y : Y μ := ⟨x,hx⟩
    have hh := ((w μ).hasSum_repr y).mapL (Y μ).subtypeL
    apply V.isClosed_topologicalClosure.mem_of_tendsto hh
    refine Eventually.of_forall fun t => V.le_topologicalClosure ?_
    refine Submodule.sum_mem _ (fun j _ => ?_)
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ,j⟩,rfl⟩)
  have hh : Vᗮ = ⊥ := by
    rw [← V.orthogonal_closure]
    exact eq_bot_iff.mpr ((Submodule.orthogonal_le he).trans_eq
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hk h.isSymmetric))
  refine ⟨ι,HilbertBasis.mkOfOrthogonalEqBot hv hh,fun i => i.1.re,fun i => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hr : ((i.1.re : ℝ) : ℂ) = i.1 := by
    apply RCLike.conj_eq_iff_re.mp
    apply h.isSymmetric.conj_eigenvalue_eq_self
    apply Module.End.hasEigenvalue_iff.mpr
    intro hz
    have hu : v i ∈ Y i.1 := (w i.1 i.2).property
    change Y i.1 = ⊥ at hz
    rw [hz] at hu
    exact hv.ne_zero i hu
  rw [hr]
  exact Module.End.mem_eigenspace_iff.mp (w i.1 i.2).property

theorem compact_reads (hk : IsCompactOperator K) (h : IsSelfAdjoint K)
    {I : Set ℝ} (hc : IsClosed I) (hi : 0 ∉ I) : ∃ S : SpectralBand, S.J = I ∧ Reads K S := by
  obtain ⟨ι,b,q,hb⟩ := compact_basis hk h
  obtain ⟨r,hr,hI⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hi)
  obtain ⟨C,hC,hC'⟩ := hk.image_closedBall_subset_compact r⁻¹
  have hf : (q ⁻¹' I).Finite := by
    apply finite_of_orthonormal_compact b hC
    intro i hi
    have hu : r ≤ |q i| := by
      by_contra! h
      exact hI (show q i ∈ Metric.ball 0 r by simpa [Metric.mem_ball] using h) hi
    have hn : (q i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (abs_pos.mp (hr.trans_le hu))
    refine hC' ⟨(q i : ℂ)⁻¹ • b i,?_,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,b.orthonormal.norm_eq_one,
        mul_one,norm_inv,Complex.norm_real,Real.norm_eq_abs]
      exact inv_anti₀ hr hu
    erw [map_smul,hb i,inv_smul_smul₀ hn]
  exact ⟨⟨ι,q,I,hf.toFinset,fun i => hf.mem_toFinset⟩,rfl,b,hb⟩

end

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype J] {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (θ : ℝ → J → E) {h : ℝ}

theorem compact_quant (hh : h ≠ 0) {a : Modes J E L} (ha : RapidModes a) :
    IsCompactOperator (quant θ h a) := by
  apply (show IsClosed {U : Op J L | IsCompactOperator U} from
    isClosed_setOfPred_isCompactOperator).mem_of_tendsto (ha.quant_summable θ h).hasSum
  exact Eventually.of_forall fun s =>
    (FiniteRange.sum s (fun k _ => finite_wave θ hh k (ha.good k))).compact

theorem compact_expand (hh : h ≠ 0) (K : ℕ) {p : ℕ → Modes J E L}
    (hp : ∀ i, RapidModes (p i)) : IsCompactOperator (expand θ K p h) := by
  unfold expand
  induction Finset.range K using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((compact_quant θ hh (hp i)).smul (h^i)).add ih

end BerryTabor.Toroidal.RapidModes
