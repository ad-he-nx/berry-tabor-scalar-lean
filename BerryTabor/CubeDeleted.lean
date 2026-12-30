module

public import BerryTabor.CubeExposure
public import BerryTabor.ConcentrationUnitVolume
public import BerryTabor.MatchingUnit

@[expose] public section


/-! # Removing the boundary strips costs vanishing normalized mass -/
noncomputable section
namespace BerryTabor.Cube
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Rare.Box.UnitGrid

variable {d : ℕ} (H : Point d → ℝ) (N : ℕ) {h : ℝ}

def retain (r : Ready h) (u : Shift d) : Retention (spectrum H h u) (kept H h u) where
  embed := {
    toFun := fun x => ⟨x.2.val,mem_all.mpr
      (Rare.Box.UnitGrid.subset r.pos x.1 (mem_active.mp x.2.property))⟩
    inj' := by
      rintro ⟨q,⟨i,hi⟩⟩ ⟨w,⟨j,hj⟩⟩ he
      have he' : i = j := congrArg Subtype.val he
      subst j
      have hq : q = w := by
        by_contra hn
        exact Set.disjoint_left.mp (disjoint r.pos hn) (mem_active.mp hi) (mem_active.mp hj)
      subst w
      rfl
  }
  level _ := rfl

lemma lower_count (r : Ready h) (u : Shift d) :
    1 - loss d h ≤ h^d * (kept H h u).size := by
  rw [loss, sub_sub_cancel]
  apply (r.retained d).trans
  change _ ≤ h^d * (Fintype.card (Σ q, { i // i ∈ active h u q }) : ℝ)
  rw [Fintype.card_sigma, Nat.cast_sum,Finset.mul_sum]
  have hc := Finset.sum_le_sum (s := Finset.univ)
    (fun (q : Q d h) _ => (patch r u q).card_lower r.positive r.large)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe] using hc


theorem rounds (hH : ContDiff ℝ ∞ H) (ξ : Draw d) :
    RoundsTo d (spectrum (proposed H N ξ)) (fun h u => (exposure H N h u).sample ξ) := by
  apply (roundsTo ((smooth H N hH ξ).of_le (by simp))).of_eventually
  intro ε hε
  have ht : Tendsto (fun h => (1+h)^d - (1 - loss d h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero,one_pow,sub_zero,sub_self] using
      ((hh.const_add 1).pow d).sub ((loss_tendsto d).const_sub 1)
  filter_upwards [eventually_ready,ht.eventually (gt_mem_nhds hε)] with h r he
  intro u
  rw [sample H N r ξ u]
  refine ⟨⟨retain _ r u⟩,?_⟩
  rw [mul_sub]
  exact (sub_le_sub (size_upper _ r.positive u) (lower_count _ r u)).trans (le_of_lt he)

theorem sizes : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u,
    (exposure H N h u).Sizes (dyadicScale h) (2*d) 1 (3^d) (h^d) := by
  filter_upwards [eventually_ready] with h r
  intro u
  constructor
  · change (Fintype.card (Q d h) : ℝ) ≤ _
    rw [count d r.pos,Nat.cast_pow,one_mul]
  · exact ae_of_all _ (fun _ q => active_mass r u q)

end BerryTabor.Cube

