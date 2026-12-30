module

public import BerryTabor.MatchingWaveDecayStep

@[expose] public section


/-!
# Matching from a bounded source energy interval

The target may be the whole spectrum. No estimate is required on a
source eigenvector whose energy is far from the observed band.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P Q : H →ₗ.[ℂ] H} {a b M ε : ℝ} (D : DiscreteBasis P) (E : DiscreteBasis Q)

def NearBand (Q : H →ₗ.[ℂ] H) (M ε : ℝ) : Prop :=
  ∃ δ : ℝ, δ < ε ∧ ∀ x : P.domain, D.Low M (x : H) →
    ∃ y : Q.domain, (y : H) = x ∧ ‖Q y - P x‖ ≤ δ * ‖(x : H)‖

theorem NearBand.on {D : DiscreteBasis P} (hn : NearBand D Q M ε)
    {s : Finset D.Index} (hs : ∀ i ∈ s, |D.level i| ≤ M) :
    D.WithinOn Q ε s := by
  obtain ⟨δ,hδ,ha⟩ := hn
  exact ⟨δ,hδ,fun x hx => ha x (fun i hi => hx i (fun h => hi.not_ge (hs i h)))⟩

variable [CompleteSpace H]

theorem band_embedding (hp : IsSelfAdjoint P) (hq : IsSelfAdjoint Q)
    (he : 0 < ε) (hn : NearBand D Q M ε)
    (hab : ∀ x ∈ Icc a b, |x| ≤ M) :
    ∃ f : (D.band a b).read.Label ↪ E.Index,
      ∀ i, |(D.band a b).read.level i - E.level (f i)| ≤ ε := by
  let S := (D.band a b).read
  let e : S.Label ↪ D.Index := ⟨Subtype.val,Subtype.val_injective⟩
  have hf (i) : {j | |S.level i - E.level j| ≤ ε}.Finite := by
    refine (E.finite (S.level i + ε)).subset ?_
    intro j hj
    change E.level j ≤ S.level i + ε
    linarith [(abs_le.mp (show |S.level i - E.level j| ≤ ε from hj)).1]
  let t (i) := (hf i).toFinset
  have ht (i j) : j ∈ t i ↔ |S.level i - E.level j| ≤ ε := (hf i).mem_toFinset
  have hc : ∀ s : Finset S.Label, s.card ≤ (s.biUnion t).card := by
    apply hall_intervals S.level E.level t ht he
    intro s u l r hl hs hu
    have hsub (i) (hi : i ∈ s.map e) : |D.level i| ≤ M := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact hab _ (((D.band a b).mem _).mp j.property)
    rw [← Finset.card_map e]
    refine D.interval_card E hp hq (hn.on hsub) hl he ?_ hu
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact hs j hj
  obtain ⟨f,hi,hu⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hc
  exact ⟨⟨f,hi⟩,fun i => (ht _ _).mp (hu i)⟩

theorem near_of_decay {κ : Type} (b : HilbertBasis κ ℂ H) {q : κ → ℝ}
    {B C : H →L[ℂ] H} (D : DiscreteBasis (perturbed b q B))
    (s : ℕ → Finset κ) (hs : IsSelfAdjoint B)
    (hM : 1 ≤ M) (ho : ∀ n, ∀ i ∉ s (n+1), 2*M ≤ q i)
    (hp : ∀ n, Propagates b (s n) (s (n+1)) B) (n : ℕ)
    (he : ∀ i ∈ s n, C (b i) = B (b i))
    (ht : (‖C‖+‖B‖)*‖B‖^n < ε) : NearBand D (perturbed b q C) M ε := by
  refine ⟨_,ht,fun x hx => ⟨x,rfl,?_⟩⟩
  change ‖C x + multiplier b q x - (B x + multiplier b q x)‖ ≤ _
  rw [add_sub_add_right_eq_sub]
  exact low_error b D s hs hM ho hp n he hx

end BerryTabor.Toroidal
