module

public import BerryTabor.RareRapidMask
public import BerryTabor.RareRapidGerm
public import BerryTabor.RapidTheory

@[expose] public section


/-!
# An explicit self-adjoint quantization on a finite chart family

Only the principal Hamiltonian and a real action cutoff are chosen by
the chart construction. The full sequence of compact Hermitian lower
symbols is computed from the fixed local rules. No uniformity of the
angular decay at infinity is assumed of the original, uncut rules.
-/

open Filter Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BerryTabor.Toroidal.RapidModes
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {K : ℕ}

structure Extension (p : J → Formal Unit L) (K : ℕ) (H G : Background J E) where
  positive : 0 < K
  smooth : ∀ j, ContDiff ℝ ∞ (H j)
  smooth_principal : ∀ j, ContDiff ℝ ∞ (G j)
  compact_principal : ∀ j, HasCompactSupport (G j)
  χ : Background J E
  smooth_cut : ∀ j, ContDiff ℝ ∞ (χ j)
  compact_cut : ∀ j, HasCompactSupport (χ j)

namespace Extension

variable {p : J → Formal Unit L} {H G : Background J E} (D : Extension p K H G)

def localSeq (p : J → Formal Unit L) (K : ℕ) (H : Background J E) (j : J) :=
  ((p j).physical K).val (fun _ => H j)

def terms (i : ℕ) : Modes J E L :=
  if i = 0 then Symbol.principal G L else
    fun j => mask (fun _ => D.χ j) (localSeq p K H j i) ()

theorem first : D.terms 0 = Symbol.principal G L := by simp [terms]

theorem trunc (i : ℕ) (hi : K ≤ i) : D.terms i = 0 := by
  have hn := ne_of_gt (D.positive.trans_le hi)
  funext j x k
  simp [terms,hn,localSeq,mask,(p j).physical_trunc (fun _ => H j) D.positive hi]

theorem adj (i : ℕ) : Toroidal.adj (D.terms i) = D.terms i := by
  by_cases hi : i = 0
  · subst i
    rw [D.first]
    funext j x k
    by_cases hk : k = 0
    · simp [Toroidal.adj,Symbol.principal,hk]
    have hn : (k : E) ≠ 0 := fun h => hk (Subtype.ext h)
    simp [Toroidal.adj,Symbol.principal,neg_eq_zero,hn]
  funext j
  rw [terms,ite_eq_right hi]
  change Toroidal.adj (mask (fun _ => D.χ j) (localSeq p K H j i)) () = _
  rw [mask_adj,localSeq,(p j).physical_adj]

theorem germ (j : J) {x : E} (he : G j =ᶠ[𝓝 x] H j) (hc : D.χ j =ᶠ[𝓝 x] 1) :
    SeqAgreeAt j () x D.terms (localSeq p K H j) := by
  intro i
  by_cases hi : i = 0
  · subst i
    rw [D.first,localSeq,(p j).physical_first]
    unfold AgreeAt
    filter_upwards [he] with y hy
    funext k
    simp only [Symbol.principal,hy]
  rw [terms,ite_eq_right hi]
  unfold AgreeAt
  filter_upwards [hc] with y hy
  funext k
  simp [mask,hy]

theorem uniform (i : ℕ) : Uniform (D.terms i) := by
  unfold terms
  split
  · intro j
    refine ⟨tsupport (G j),D.compact_principal j,fun k x hx => ?_⟩
    simp [Symbol.principal,image_eq_zero_of_notMem_tsupport hx]
  exact assemble_uniform (b := fun j => mask (fun _ => D.χ j) (localSeq p K H j i))
    (fun j => mask_uniform (fun _ => D.compact_cut j) _)

variable [Fintype J] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem rapid (i : ℕ) : RapidModes (D.terms i) := by
  unfold terms
  split
  · exact (Nice.principal L D.smooth_principal D.compact_principal).rapidModes
  exact assemble (b := fun j => mask (fun _ => D.χ j) (localSeq p K H j i)) fun j =>
    (((p j).physical K).rule i).compactify (fun _ => D.smooth j)
      (fun _ => D.smooth_cut j) (fun _ => D.compact_cut j)

variable (θ : ℝ → J → E)

theorem represents : Represents θ K (expand θ K D.terms) D.terms :=
  ⟨D.rapid,D.uniform,D.trunc,by rw [sub_self]; exact Remainder.zero⟩

theorem selfAdjoint (h : ℝ) : IsSelfAdjoint (expand θ K D.terms h) := by
  have hh := expand_star θ K D.rapid
  simp_rw [D.adj] at hh
  exact congrFun hh h

end Extension
end BerryTabor.Toroidal.RapidModes
