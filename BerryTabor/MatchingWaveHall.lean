module

public import BerryTabor.MatchingWaveProjection
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.SetTheory.Cardinal.SchroederBernstein

@[expose] public section


/-!
# Uniform perturbation bounds with exact multiplicities

The interval dimension estimate extends to unions of windows by
splitting at gaps. Infinite Hall matching in both directions and
Schröder–Bernstein then identify all labels with a uniform energy error.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Set
open scoped Classical

variable {ι κ : Type} {ε : ℝ}

theorem hall_intervals (x : ι → ℝ) (y : κ → ℝ) (t : ι → Finset κ)
    (ht : ∀ i j, j ∈ t i ↔ |x i - y j| ≤ ε) (he : 0 < ε)
    (hc : ∀ (s : Finset ι) (u : Finset κ) (a b : ℝ), a ≤ b →
      (∀ i ∈ s, x i ∈ Icc a b) → (∀ j, y j ∈ Icc (a-ε) (b+ε) → j ∈ u) →
      s.card ≤ u.card) (s : Finset ι) :
    s.card ≤ (s.biUnion t).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    obtain ⟨l,hl,hlo⟩ := s.exists_min_image x hn
    obtain ⟨u,hu,hup⟩ := s.exists_max_image x hn
    by_cases h : ∀ j, y j ∈ Icc (x l - ε) (x u + ε) → j ∈ s.biUnion t
    · exact hc _ _ _ _ (hlo u hu) (fun i hi => ⟨hlo i hi,hup i hi⟩) h
    push Not at h
    obtain ⟨j,hj,hj'⟩ := h
    have hgap (i) (hi : i ∈ s) : ε < |x i - y j| := by
      exact lt_of_not_ge fun hh => hj' (Finset.mem_biUnion.mpr ⟨i,hi,(ht _ _).mpr hh⟩)
    have hleft : x l < y j := by
      rcases lt_abs.mp (hgap l hl) with h|h <;> linarith [hj.1]
    have hright : y j < x u := by
      rcases lt_abs.mp (hgap u hu) with h|h <;> linarith [hj.2]
    let L := s.filter (fun i => x i ≤ y j)
    let R := s.filter (fun i => y j < x i)
    have hL : L ⊂ s := by
      refine ⟨Finset.filter_subset _ _,fun hs => hright.not_ge ?_⟩
      exact (Finset.mem_filter.mp (hs hu)).2
    have hR : R ⊂ s := by
      refine ⟨Finset.filter_subset _ _,fun hs => hleft.not_ge ?_⟩
      exact (Finset.mem_filter.mp (hs hl)).2.le
    have hpart : s = L ∪ R := by
      ext i
      simp only [L,R,Finset.mem_union,Finset.mem_filter]
      grind
    have hd : Disjoint L R := by
      refine Finset.disjoint_left.mpr fun i hi hi' => ?_
      exact (Finset.mem_filter.mp hi').2.not_ge (Finset.mem_filter.mp hi).2
    have hw : Disjoint (L.biUnion t) (R.biUnion t) := by
      refine Finset.disjoint_left.mpr fun k hk hk' => ?_
      obtain ⟨i,hi,hik⟩ := Finset.mem_biUnion.mp hk
      obtain ⟨i',hi',hik'⟩ := Finset.mem_biUnion.mp hk'
      obtain ⟨hi,hij⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi',hij'⟩ := Finset.mem_filter.mp hi'
      have hl' := hgap i hi
      have hr' := hgap i' hi'
      rw [abs_of_nonpos (sub_nonpos.mpr hij)] at hl'
      rw [abs_of_pos (sub_pos.mpr hij')] at hr'
      linarith [(abs_le.mp ((ht _ _).mp hik)).1,(abs_le.mp ((ht _ _).mp hik')).2]
    rw [hpart,Finset.union_biUnion,Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hw]
    exact Nat.add_le_add (ih _ hL) (ih _ hR)

namespace DiscreteBasis

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Q : H →ₗ.[ℂ] H} (D : DiscreteBasis P) (E : DiscreteBasis Q)

theorem embedding (hp : IsSelfAdjoint P) (hq : IsSelfAdjoint Q)
    (he : 0 < ε) (hn : Within P Q ε) :
    ∃ f : D.Index ↪ E.Index, ∀ i, |D.level i - E.level (f i)| ≤ ε := by
  have hf (i) : {j | |D.level i - E.level j| ≤ ε}.Finite := by
    refine (E.finite (D.level i + ε)).subset ?_
    intro j hj
    change E.level j ≤ D.level i + ε
    linarith [(abs_le.mp (show |D.level i - E.level j| ≤ ε from hj)).1]
  let t (i) := (hf i).toFinset
  have ht (i j) : j ∈ t i ↔ |D.level i - E.level j| ≤ ε := (hf i).mem_toFinset
  have hc := hall_intervals D.level E.level t ht he
    (fun s _ _ _ hab => D.interval_card E hp hq (D.withinOn hn s) hab he)
  obtain ⟨f,hi,hu⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hc
  exact ⟨⟨f,hi⟩,fun i => (ht _ _).mp (hu i)⟩

theorem matching (hp : IsSelfAdjoint P) (hq : IsSelfAdjoint Q)
    (he : 0 < ε) (hn : Within P Q ε) (hm : Within Q P ε) :
    ∃ f : D.Index ≃ E.Index, ∀ i, |D.level i - E.level (f i)| ≤ ε := by
  obtain ⟨f,hf⟩ := D.embedding E hp hq he hn
  obtain ⟨g,hg⟩ := E.embedding D hq hp he hm
  obtain ⟨m,hb,hr⟩ := Function.Embedding.schroeder_bernstein_of_rel f.injective g.injective
    (fun i j => |D.level i - E.level j| ≤ ε) hf
    (fun j => (abs_sub_comm _ _).trans_le (hg j))
  exact ⟨Equiv.ofBijective m hb,hr⟩

end DiscreteBasis
end BerryTabor.Toroidal
