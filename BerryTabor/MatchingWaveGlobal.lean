module

public import BerryTabor.MatchingWaveModel

@[expose] public section


/-!
# Exact global chart transfer

When the physical operator is the Fourier model itself, its chart map
is the identity. Every word is unitary, so the Gram and intertwining
remainders vanish before and after conjugation.
-/

noncomputable section

namespace BerryTabor

open Filter Topology Symbol
open scoped Classical

variable {d : ℕ} {V : PhaseBand} {r : Profile} {G : ChartModel d V r}
    {S : ℝ → SpectralBand}

namespace Symbol.Model

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Model G H}

theorem selfAdjoint_full {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) :
    IsSelfAdjoint (A.toPMap ⊤) := by
  rw [LinearPMap.isSelfAdjoint_def,
    A.toPMap_adjoint_eq_adjoint_toPMap_of_dense (by simp)]
  exact congrArg (fun T : H →L[ℂ] H => T.toPMap ⊤) ha.star_eq

theorem egorov_of_global
    (ho : ∀ h, Orthonormal ℂ fun i : (G.grid h).Label => M.e h i 0)
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ b : HilbertBasis (S h).K ℂ H,
      ∀ k, M.P h (b k) = ((S h).energy k : ℂ) • b k) :
    Egorov M S := by
  intro W hw
  refine ⟨1,0,0,zero_le_one,le_rfl,?_⟩
  filter_upwards [hb] with h hh
  obtain ⟨b,he⟩ := hh
  refine ⟨{
    E := H
    P := (M.P h).toPMap ⊤
    selfAdjoint := selfAdjoint_full (M.sa h)
    basis := b
    dom := fun _ => Submodule.mem_top
    eigen := he
    U := ContinuousLinearMap.id ℂ H
    bound := ContinuousLinearMap.norm_id_le
    range := fun _ => Submodule.mem_top
    gram := ?_
    egorov := ?_ }⟩
  · intro i j
    rw [ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.inner_map_map_of_mem_unitary (hw.unit h),
      orthonormal_iff_ite.mp (ho h),sub_self,norm_zero,zero_mul]
  · intro i
    change ‖M.P h (W h (M.e h i 0)) - M.P h (W h (M.e h i 0))‖ ≤ 0 * h^(order d)
    rw [sub_self,norm_zero,zero_mul]

end Symbol.Model

namespace Toroidal

variable (G : ChartModel d V r)
    (C : Calculus (Op G.J G.L) (Modes G.J G.E G.L) (order d))
    (hC : ∀ Q ∈ C.ops, Represents G.θ (order d) Q (fun i => C.c i Q))
    (rules : WeylRules C (G.H 0) G.charts.ω)
    (P : Family (Op G.J G.L)) (op : P ∈ C.ops) (sa : ∀ h, IsSelfAdjoint (P h))
    (first : C.c 0 P = principal (G.H 0) G.L)

theorem egorov
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ b : HilbertBasis (S h).K ℂ (F G.J G.L),
      ∀ k, P h (b k) = ((S h).energy k : ℂ) • b k) :
    Egorov (model G C hC rules P op sa first) S :=
  Model.egorov_of_global (M := model G C hC rules P op sa first)
    (vector_orthonormal G) hb

end Toroidal
end BerryTabor
