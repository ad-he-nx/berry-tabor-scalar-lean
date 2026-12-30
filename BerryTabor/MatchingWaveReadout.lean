module

public import BerryTabor.MatchingWaveElliptic
public import BerryTabor.MatchingUnitReadout

@[expose] public section


/-!
# Multiplicities for an elliptic torus band

A bounded compactification supplies an enumeration for the full
operator. In the chosen band the eigenspaces are finite dimensional,
and all alternative enumerations have exactly the same multiplicities.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set
open scoped Classical

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : H →ₗ.[ℂ] H} {I : Set ℝ} {S : SpectralBand} {X Y : Spectrum} {c : ℝ}

/-- The whole band, with finite-dimensional eigenspaces. -/
def Enumerates (P : H →ₗ.[ℂ] H) (I : Set ℝ) (X : Spectrum) : Prop :=
  (∀ i, X.level i ∈ I) ∧ ∀ t ∈ I, FiniteDimensional ℂ (eigenspace P t) ∧
    X.multiplicity t = Module.finrank ℂ (eigenspace P t)

theorem Enumerates.unique (hx : Enumerates P I X) (hy : Enumerates P I Y) (t : ℝ) :
    X.multiplicity t = Y.multiplicity t := by
  by_cases ht : t ∈ I
  · exact (hx.2 t ht).2.trans (hy.2 t ht).2.symm
  have hn (Z : Spectrum) (hz : ∀ i, Z.level i ∈ I) : Z.multiplicity t = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact ht ((Finset.mem_filter.mp hi).2 ▸ hz i)
  exact (hn X hx.1).trans (hn Y hy.1).symm

def unshift (c : ℝ) (Y : Spectrum) : Spectrum :=
  ⟨Y.Label,inferInstance,fun i => Y.level i + c⟩

theorem unshift_multiplicity (c : ℝ) (Y : Spectrum) (t : ℝ) :
    (unshift c Y).multiplicity t = Y.multiplicity (t-c) := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  exact eq_sub_iff_add_eq.symm

variable [CompleteSpace H] {B T : H →L[ℂ] H}

theorem Reads.enumerates (hs : Reads T S) (hT : IsSelfAdjoint T) :
    Enumerates (T.toPMap ⊤) S.J S.read := by
  obtain ⟨b,hb⟩ := hs
  refine ⟨fun i => (S.mem _).mp i.property,?_⟩
  intro t ht
  let s := S.labels.filter (fun k => S.energy k = t)
  have he (k) : k ∈ s ↔ S.energy k = t := by
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun hk => (S.mem k).mpr (hk ▸ ht)
  have hsa := Symbol.Model.selfAdjoint_full hT
  constructor
  · rw [eigenspace_eq_span b S.energy _ hsa (fun _ => Submodule.mem_top) hb t s he]
    exact Module.Finite.span_of_finite ℂ (finite_range _)
  rw [eigenspace_finrank b S.energy _ hsa (fun _ => Submodule.mem_top) hb t s he]
  change (S.labels.attach.filter fun i => S.energy i.val = t).card = _
  rw [Finset.filter_attach (fun k => S.energy k = t),Finset.card_map,Finset.card_attach]

variable (b : HilbertBasis κ ℂ H) (a f : κ → ℝ)
    (hB : IsSelfAdjoint B) (hT : IsSelfAdjoint T)
    (he : ∀ k, T (b k) = (f k : ℂ) • b k + B (b k))
    (ho : ∀ t ∈ I, ∀ k, f k = a k - c ∨ (a k ≠ t ∧ f k ≠ t-c ∧ B (b k) = 0))
    (hs : Reads T S) (hj : ∀ t, t ∈ I ↔ t-c ∈ S.J)

include hB hT he ho hs hj

theorem perturbed_readout : Enumerates (perturbed b a B) I (unshift c S.read) := by
  have hen := hs.enumerates hT
  constructor
  · intro i
    apply (hj _).mpr
    change S.read.level i + c - c ∈ _
    rw [add_sub_cancel_right]
    exact hen.1 i
  intro t ht
  rw [perturbed_eigenspace b a f hB hT he (ho t ht),unshift_multiplicity]
  exact hen.2 _ ((hj t).mp ht)

theorem perturbed_multiplicity (hx : Enumerates (perturbed b a B) I X) (t : ℝ) :
    X.multiplicity t = S.read.multiplicity (t-c) :=
  (hx.unique (perturbed_readout b a f hB hT he ho hs hj) t).trans
    (unshift_multiplicity c S.read t)

end BerryTabor.Toroidal
