module

public import BerryTabor.MatchingWaveHall
public import BerryTabor.MatchingWaveLocality

@[expose] public section


/-!
# Comparing a pair of finite readouts from matched complete bases
-/

noncomputable section

namespace BerryTabor.Toroidal

open MeasureTheory Set Filter Topology
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P Q : H →ₗ.[ℂ] H} (D : DiscreteBasis P) (E : DiscreteBasis Q)

def observedFactor (B : Band) (p : Test) (a b e δ x : ℝ) : ℝ :=
  if x ∈ Icc a b then p.factor ((B.F x - B.F e) / δ) else 1

theorem observed_nonneg (B : Band) (p : Test) (a b e δ x : ℝ) :
    0 ≤ observedFactor B p a b e δ x := by
  unfold observedFactor
  split_ifs
  · exact (p.factor_mem _).1
  exact zero_le_one

theorem observed_test (B : Band) (p : Test) (a b e δ : ℝ)
    (s : Finset D.Index) (hs : ∀ i, D.level i ∈ Icc a b → i ∈ s) :
    unfoldedTest p (D.band a b).read B.F δ (B.F e) =
      ∏ i ∈ s, observedFactor B p a b e δ (D.level i) := by
  let t : Finset D.Index := (D.band a b).labels
  have ht (i) : i ∈ t ↔ D.level i ∈ Icc a b := (D.band a b).mem i
  have hsub : t ⊆ s := fun i hi => hs i ((ht _).mp hi)
  rw [← Finset.prod_subset (f := fun i => observedFactor B p a b e δ (D.level i)) hsub
    (fun i _ hi => ite_eq_right (mt (ht i).mpr hi))]
  change (∏ i : ↥t, p.factor ((B.F (D.level i.val) - B.F e) / δ)) = _
  rw [← Finset.prod_attach t (fun i => observedFactor B p a b e δ (D.level i))]
  apply Finset.prod_congr rfl
  intro i _
  exact (ite_eq_left ((ht i.val).mp i.property)).symm

theorem matched_evaluation (B : Band) (p l u : Test) (a b e δ : ℝ)
    (m : D.Index ≃ E.Index)
    (hf : ∀ i, observedFactor B u a b e δ (D.level i) ≤
      observedFactor B p a b e δ (E.level (m i)) ∧
      observedFactor B p a b e δ (E.level (m i)) ≤
      observedFactor B l a b e δ (D.level i)) :
    unfoldedTest u (D.band a b).read B.F δ (B.F e) ≤
      unfoldedTest p (E.band a b).read B.F δ (B.F e) ∧
    unfoldedTest p (E.band a b).read B.F δ (B.F e) ≤
      unfoldedTest l (D.band a b).read B.F δ (B.F e) := by
  let s : Finset D.Index := (D.band a b).labels
  let t : Finset E.Index := (E.band a b).labels
  let A := s ∪ (t.map m.symm.toEmbedding)
  have hs (i) (hi : D.level i ∈ Icc a b) : i ∈ A :=
    Finset.mem_union_left _ (((D.band a b).mem i).mpr hi)
  have ht (i) (hi : E.level i ∈ Icc a b) : i ∈ A.map m.toEmbedding := by
    refine Finset.mem_map.mpr ⟨m.symm i,?_,m.apply_symm_apply _⟩
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,((E.band a b).mem i).mpr hi,rfl⟩)
  rw [observed_test D _ _ _ _ _ _ A hs,observed_test D _ l _ _ _ _ A hs,
    observed_test E _ _ _ _ _ _ _ ht,Finset.prod_map]
  exact ⟨Finset.prod_le_prod₀ (fun _ _ => observed_nonneg _ _ _ _ _ _ _) (fun i _ => (hf i).1),
    Finset.prod_le_prod₀ (fun _ _ => observed_nonneg _ _ _ _ _ _ _) (fun i _ => (hf i).2)⟩

theorem observed_bracket {B : Band} {p l u : Test} {a b e δ η x y : ℝ} {n : ℕ}
    (hp : p.Supported n) (hl : l.Supported n) (hu : u.Supported n)
    (hf : ∀ x y, |x-y| < η → u.factor x ≤ p.factor y ∧ p.factor y ≤ l.factor x)
    (hj : let X := (B.F x - B.F e) / δ
          let Y := (B.F y - B.F e) / δ
          ((x ∈ Icc a b ↔ y ∈ Icc a b) ∧ |X-Y| < η) ∨ (n:ℝ) < |X| ∧ (n:ℝ) < |Y|) :
    observedFactor B u a b e δ x ≤ observedFactor B p a b e δ y ∧
    observedFactor B p a b e δ y ≤ observedFactor B l a b e δ x := by
  unfold observedFactor
  dsimp only at hj
  rcases hj with ⟨hm,hj⟩|⟨hx,hy⟩
  · by_cases h : x ∈ Icc a b
    · simp only [ite_eq_left h,ite_eq_left (hm.mp h)]
      exact hf _ _ hj
    simp [h,mt hm.mpr h]
  simp [hp _ hy,hl _ hx,hu _ hx]

end BerryTabor.Toroidal
