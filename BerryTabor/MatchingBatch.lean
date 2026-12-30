module

public import BerryTabor.Batch

@[expose] public section


/-!
# Mesh comparison on a finite family of cubes

The shift coordinates of each cube are drawn from their own block.
Rounding commutes with taking a block. All estimates are uniform over
the full shift product, including unrelated changes between cubes.
-/

noncomputable section

namespace BerryTabor.Batch

open Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point)
open Rare.Box.UnitGrid (spectrum Q I active Ready)

variable {m d : ℕ} {H : Fin m → Point d → ℝ} {h : ℝ}

theorem shift_round (u : Shift (m*d)) (k : Fin m) (j : ℕ) :
    shift (roundShift d j u) k = roundShift d j (shift u k) := rfl

theorem grid_size (H : Fin m → Point d → ℝ) (h : ℝ) (u : Shift (m*d)) :
    (grid H h u).size = ∑ k, (spectrum (H k) h (shift u k)).size := by
  change (Fintype.card (Σ k, (spectrum (H k) h (shift u k)).Label) : ℝ) = _
  rw [Fintype.card_sigma,Nat.cast_sum]
  rfl

theorem kept_size (H : Fin m → Point d → ℝ) (h : ℝ) (u : Shift (m*d)) :
    (kept H h u).size = ∑ k, (Cube.kept (H k) h (shift u k)).size := by
  change (Fintype.card (Σ q : Fin m × Q d h, ↥(active h (shift u q.1) q.2)) : ℝ) = _
  rw [Fintype.card_sigma,Fintype.sum_prod_type,Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = (Fintype.card (Σ q : Q d h, ↥(active h (shift u k) q)) : ℝ)
  rw [Fintype.card_sigma]

theorem weyl (H : Fin m → Point d → ℝ) (s : ℝ → Shift (m*d)) :
    Weyl d (fun h => grid H h (s h)) m := by
  have he := tendsto_finsetSum Finset.univ
    (fun k _ => Rare.Box.UnitGrid.weyl (H k) (fun h => shift (s h) k))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  apply he.congr'
  exact Eventually.of_forall fun h => by simp only [grid_size,Finset.mul_sum]

theorem boundedMass (H : Fin m → Point d → ℝ) (s : ℝ → Shift (m*d)) :
    BoundedMass d (fun h => grid H h (s h)) := (weyl H s).bounded

def combine (H : Fin m → Point d → ℝ) {h t : ℝ} {u v : Shift (m*d)}
    (c : ∀ k, Coupling (spectrum (H k) h (shift u k)) (spectrum (H k) t (shift v k))) :
    Coupling (grid H h u) (grid H t v) where
  J := Σ k, (c k).J
  finite := inferInstance
  left := Function.Embedding.sigmaMap (Function.Embedding.refl _) (fun k => (c k).left)
  right := Function.Embedding.sigmaMap (Function.Embedding.refl _) (fun k => (c k).right)

theorem combine_size {t : ℝ} {u v : Shift (m*d)}
    (c : ∀ k, Coupling (spectrum (H k) h (shift u k)) (spectrum (H k) t (shift v k))) :
    (combine H c).size = ∑ k, (c k).size := by
  change (Fintype.card (Σ k, (c k).J) : ℝ) = _
  rw [Fintype.card_sigma,Nat.cast_sum]
  rfl

theorem combine_defect {t : ℝ} {u v : Shift (m*d)}
    (c : ∀ k, Coupling (spectrum (H k) h (shift u k)) (spectrum (H k) t (shift v k))) :
    (combine H c).defect = ∑ k, (c k).defect := by
  simp only [Coupling.defect, grid_size, combine_size, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

theorem fullRounds (hs : ∀ k, ContDiff ℝ ∞ (H k)) :
    RoundsTo d (grid H) (grid H) := by
  have E (k : Fin m) :=
    Rare.Box.UnitGrid.roundsTo ((hs k).of_le (by simp))
  unfold RoundsTo at E
  choose M K hM hK using E
  refine ⟨∑ k, M k, ∑ k, |K k|, Finset.sum_nonneg fun k _ => hM k,fun η hη => ?_⟩
  let δ := η / (m+1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : (m : ℝ)*δ ≤ η := by
    refine (mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ m+1 by linarith) hδ.le).trans_eq ?_
    exact mul_div_cancel₀ η (by positivity)
  filter_upwards [eventually_all.mpr (fun k => hK k δ hδ),self_mem_nhdsWithin] with h hh h₀
  change 0 < h at h₀
  intro u
  let v := roundShift d (dyadicScale h) u
  choose c hc he hsize using fun k => hh k (shift u k)
  refine ⟨combine H (u := u) (v := v) c,?_,?_,?_⟩
  · rintro ⟨k,i⟩
    exact (hc k i).trans (mul_le_mul_of_nonneg_right ((le_abs_self (K k)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (K j)) (Finset.mem_univ k))) (by positivity))
  · erw [combine_defect (u := u) (v := v) c,Finset.mul_sum]
    exact (Finset.sum_le_sum (fun k _ => he k)).trans
      (by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hsmall)
  · erw [combine_size (u := u) (v := v) c,Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hsize k

def retention (H : Fin m → Point d → ℝ) (r : Ready h) (u : Shift (m*d)) :
    Retention (grid H h u) (kept H h u) where
  embed := {
    toFun := fun x => ⟨x.1.1,(Cube.retain (H x.1.1) r (shift u x.1.1)).embed ⟨x.1.2,x.2⟩⟩
    inj' := by
      rintro ⟨⟨k,q⟩,i⟩ ⟨⟨l,w⟩,j⟩ he
      have hk : k = l := congrArg Sigma.fst he
      subst l
      have he' : (Cube.retain (H k) r (shift u k)).embed ⟨q,i⟩ =
          (Cube.retain (H k) r (shift u k)).embed ⟨w,j⟩ :=
        eq_of_heq (Sigma.mk.inj he).2
      have hh := (Cube.retain (H k) r (shift u k)).embed.injective he'
      cases hh
      rfl
  }
  level _ := rfl

theorem rounds (hs : ∀ k, ContDiff ℝ ∞ (H k)) :
    RoundsTo d (grid H) (kept H) := by
  apply (fullRounds hs).of_eventually
  intro ε hε
  open Rare.Box.UnitGrid in
    have ht : Tendsto (fun h => m * ((1+h)^d - (1 - loss d h))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hh : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [add_zero,one_pow,sub_zero,sub_self,mul_zero] using
        (((hh.const_add 1).pow d).sub ((loss_tendsto d).const_sub 1)).const_mul (m:ℝ)
  filter_upwards [Rare.Box.UnitGrid.eventually_ready,ht.eventually (gt_mem_nhds hε)]
    with h r he
  intro u
  refine ⟨⟨retention H r u⟩,?_⟩
  rw [grid_size,kept_size,← Finset.sum_sub_distrib,Finset.mul_sum]
  have hb (k : Fin m) : h^d * ((spectrum (H k) h (shift u k)).size -
      (Cube.kept (H k) h (shift u k)).size) ≤
      (1+h)^d - (1 - Rare.Box.UnitGrid.loss d h) := by
    rw [mul_sub]
    exact sub_le_sub (Rare.Box.UnitGrid.size_upper _ r.positive _) (Cube.lower_count _ r _)
  apply (Finset.sum_le_sum (fun k _ => hb k)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_lt he

end BerryTabor.Batch
