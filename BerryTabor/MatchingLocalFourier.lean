module

public import BerryTabor.MatchingPatchGraph

@[expose] public section


/-!
# Finite systems of localized Fourier transforms

Each channel is a bounded map from the physical Hilbert space to a
Hilbert space with a countable Fourier basis. The maps preserve the
inner product after summation. The bound on a single adjoint column is
the mass of one squared partition function in the chart.
-/

noncomputable section
namespace BerryTabor.Toroidal

open Matching Set Filter Topology
open scoped Classical

variable {J κ E Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype J]

structure FourierFrame (J κ Y E : Type) [Fintype J]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  basis : HilbertBasis κ ℂ E
  channel : J → Y →L[ℂ] E
  mass : J → ℝ
  inner_sum : ∀ u v, ∑ j, inner ℂ (channel j u) (channel j v) = inner ℂ u v
  column : ∀ j k, ‖(channel j).adjoint (basis k)‖^2 ≤ mass j

namespace FourierFrame
variable (F : FourierFrame J κ Y E)
    {P : Y →ₗ.[ℂ] Y} {q : J → κ → ℝ} {δ : ℝ}

theorem square (v : Y) : ∑ j, ‖F.channel j v‖^2 = ‖v‖^2 := by
  have h := F.inner_sum v v
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    ← Complex.ofReal_sum] at h
  exact_mod_cast h

theorem reconstruct (v : Y) :
    ∑ j, (F.channel j).adjoint (F.channel j v) = v := by
  apply ext_inner_left ℂ
  intro u
  rw [_root_.inner_sum]
  simp only [ContinuousLinearMap.adjoint_inner_right,F.inner_sum]

theorem bessel {ι : Type} [Fintype ι] {v : ι → Y} (hv : Orthonormal ℂ v) (j : J) (k : κ) :
    ∑ i, ‖inner ℂ (F.basis k) (F.channel j (v i))‖^2 ≤ F.mass j := by
  refine le_trans ?_ ((hv.sum_inner_products_le ((F.channel j).adjoint (F.basis k))
    (s := Finset.univ)).trans (F.column j k))
  simp only [ContinuousLinearMap.adjoint_inner_right]
  exact Finset.sum_le_sum fun _ _ => le_of_eq (congrArg (· ^ 2) (norm_inner_symm _ _))

/-- A graph-norm comparison of the localized operator with the principal
symbols frozen in the base variable of each chart. -/
def Estimate (P : Y →ₗ.[ℂ] Y) (q : J → κ → ℝ) (δ : ℝ) :=
  ∀ v : P.domain, ∃ z : J → E,
    (∀ j k, inner ℂ (F.basis k) (z j) =
      (q j k : ℂ) * inner ℂ (F.basis k) (F.channel j (v:Y))) ∧
    ∑ j, ‖z j - F.channel j (P v)‖^2 ≤ δ * (‖(v:Y)‖^2 + ‖P v‖^2)

theorem estimate_domain (he : F.Estimate P q δ) (j : J) (x : P.domain) :
    F.channel j (x:Y) ∈ (multiplier F.basis (q j)).domain := by
  obtain ⟨z,hz,_⟩ := he x
  exact ⟨z j,hz j⟩

omit [Fintype J] in
theorem compact_diagonal (b : HilbertBasis κ ℂ E) {a : κ → ℝ}
    (hf : ∀ R, {k | a k ≤ R}.Finite) :
    IsCompactOperator (graphProjection (multiplier b a)) := by
  obtain ⟨m,hm⟩ := lower_bound hf
  obtain ⟨K,hK,_,hi⟩ := diagonal_inverse b hf (show (0:ℝ) < 1 by norm_num)
    (c := 1-m) (fun k => by linarith [hm k])
  exact (inverts_of_right (multiplier_selfAdjoint b a) hK hi).graph

/- If a channel sends the operator domain into a compactly embedded
local domain, its restriction to the physical graph is compact. -/
omit [Fintype J] in
theorem compact_channel (L : Y →L[ℂ] E) {Q : E →ₗ.[ℂ] E}
    (hp : IsSelfAdjoint P) (hq : IsSelfAdjoint Q) (hc : IsCompactOperator (graphProjection Q))
    (hd : ∀ x : P.domain, L (x:Y) ∈ Q.domain) :
    IsCompactOperator (L.comp (graphProjection P)) := by
  have hp' : IsClosed (P.graph : Set (Y × Y)) := hp.isClosed
  have hq' : IsClosed (Q.graph : Set (E × E)) := hq.isClosed
  let : CompleteSpace P.graph := hp'.isComplete.completeSpace_coe
  let : CompleteSpace Q.graph := hq'.isComplete.completeSpace_coe
  let T := L.comp (graphProjection P)
  have ht (x : P.graph) : T x ∈ Q.domain := by
    obtain ⟨y,hy⟩ := P.mem_graph_iff'.mp x.property
    change L x.val.1 ∈ Q.domain
    rw [← hy]
    exact hd y
  let D := T.toLinearMap.codRestrict Q.domain ht
  let S := (T.toLinearMap.prod (Q.toFun.comp D)).codRestrict Q.graph
    (fun x => Q.mem_graph (D x))
  have hs : IsClosed (S.graph : Set (P.graph × Q.graph)) := by
    have he : (S.graph : Set (P.graph × Q.graph)) =
        {z | T z.1 = graphProjection Q z.2} := by
      ext z
      change z.2 = S z.1 ↔ T z.1 = z.2.val.1
      rw [eq_comm]
      constructor
      · intro hz
        exact congrArg (fun t : Q.graph => t.val.1) hz
      intro hz
      apply Subtype.ext
      obtain ⟨y,hy⟩ := Q.mem_graph_iff'.mp z.2.property
      rw [← hy] at hz ⊢
      have hh : D z.1 = y := Subtype.ext hz
      change ((D z.1:E),Q (D z.1)) = _
      rw [hh]
    rw [he]
    exact isClosed_eq (T.continuous.comp continuous_fst)
      ((graphProjection Q).continuous.comp continuous_snd)
  exact hc.comp_clm (⟨S,S.continuous_of_isClosed_graph hs⟩ : P.graph →L[ℂ] Q.graph)

theorem compact (hp : IsSelfAdjoint P) (he : F.Estimate P q δ)
    (hf : ∀ j R, {k | q j k ≤ R}.Finite) :
    IsCompactOperator (graphProjection P) := by
  have heq : graphProjection P = ∑ j,
      (F.channel j).adjoint.comp ((F.channel j).comp (graphProjection P)) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    exact (F.reconstruct _).symm
  rw [heq]
  apply (compactOperator (RingHom.id ℂ) P.graph Y).sum_mem
  intro j _
  exact (compact_channel (F.channel j) hp (multiplier_selfAdjoint F.basis (q j))
    (compact_diagonal F.basis (hf j)) (F.estimate_domain he j)).clm_comp (F.channel j).adjoint

theorem graph (hp : IsSelfAdjoint P) (hl : ∃ m, Semibounded P m)
    (he : F.Estimate P q δ) (hf : ∀ j R, {k | q j k ≤ R}.Finite) : CompactGraph P :=
  ⟨hp,hl,F.compact hp he hf⟩

end FourierFrame
end BerryTabor.Toroidal
