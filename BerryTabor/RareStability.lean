module

public import BerryTabor.MatchingRegion
public import BerryTabor.ConcentrationInterpolation

@[expose] public section


/-!
# Stability under remainders smaller than the mean level spacing

A perturbation of size o(h^d) on each fixed compact action set preserves
the local laws simultaneously on all admissible frames. The remainder
need not be smooth in h and may depend on the sampled principal symbol.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace BerryTabor

/-- Stability of the interval law under almost complete matching with
vanishing relative errors. -/
theorem RationalLaw.stable {d : ℕ} {X Y : ℝ → Spectrum} {r : Profile}
    (hl : RationalLaw d X r) (hb : BoundedMass d X)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ c : Coupling (X h) (Y h), c.Close (δ * h^d) ∧ h^d * c.defect ≤ δ) :
    RationalLaw d Y r := by
  obtain ⟨M,hM,hm⟩ := hb
  intro a b hab p
  have hlt : (a : ℝ) < b := by exact_mod_cast hab
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hu⟩ := physical_average_uniform hlt p hM.le (half_pos hε)
  filter_upwards [hc δ hδ, hm, self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp (hl a b hab p)) (ε/2) (half_pos hε)]
    with h he hmass (hh : 0 < h) hlim
  obtain ⟨c,hclose,hdef⟩ := he
  have hp := pow_pos hh d
  have hbound := hu _ _ c _ _ hp le_rfl (by rw [sub_self]; positivity) hclose hdef
    ((mul_le_mul_of_nonneg_left c.size_le_left hp.le).trans hmass)
  rw [physical_eq,physical_eq, ← Real.dist_eq, dist_comm] at hbound
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hbound hlim).trans_eq
    (add_halves ε))

namespace Batch.Moving
open Rare.Box (Point core)
open Rare.Box.UnitGrid (point mem_all)

variable {m d : ℕ} {W : Set (Point d)} {P Q : ℝ → Point d → ℝ}

/-- Uniform o(h^d) on compact subsets, with the same principal symbol. -/
def SameExpansion (W : Set (Point d)) (P Q : ℝ → Point d → ℝ) : Prop :=
  P 0 = Q 0 ∧ ∀ K ⊆ W, IsCompact K → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ K, |P h x - Q h x| ≤ δ * h^d

/-- A bounded remainder at order d+1 suffices. -/
theorem SameExpansion.of_bound (h₀ : P 0 = Q 0)
    (hb : ∀ K ⊆ W, IsCompact K → ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, |P h x - Q h x| ≤ C * h^(d+1)) :
    SameExpansion W P Q := by
  refine ⟨h₀,?_⟩
  intro K hk hK δ hδ
  obtain ⟨C,hC⟩ := hb K hk hK
  have ht : Tendsto (fun h => C*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have tc : Continuous (fun h : ℝ => C*h) := continuous_const.mul continuous_id
    simpa using (tc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  filter_upwards [hC,ht.eventually (gt_mem_nhds hδ),self_mem_nhdsWithin]
    with h hh (hc : C*h < δ) (hp : 0 < h)
  intro x hx
  refine (hh x hx).trans ?_
  rw [pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc.le (pow_nonneg hp.le _)

theorem OnFrames.stable (hs : OnFrames W P) (he : SameExpansion W P Q) : OnFrames W Q := by
  intro m L F hL hr hd hw hp u
  rw [← he.1] at hp ⊢
  let K := ⋃ i, core (F i).lo L
  have hK : IsCompact K := isCompact_iUnion fun _ => isCompact_Icc
  have hL' : 0 < (L : ℝ) := Rat.cast_pos.mpr hL
  apply (hs m L F hL hr hd hw hp u).stable (actions_weyl P F hL' hd u).bounded
  intro δ hδ
  filter_upwards [he.2 K (iUnion_subset hw) hK δ hδ] with h hh
  let X := actions F L (P h) h (u h)
  let Y := actions F L (Q h) h (u h)
  let c : Coupling X Y := ⟨X.Label,inferInstance,Function.Embedding.refl _,Function.Embedding.refl _⟩
  refine ⟨c,?_,?_⟩
  · intro j
    let x := point (h/L) (shift (twists F L h (u h)) j.1) j.2.val
    have hx : x ∈ core 0 1 := mem_all.mp j.2.property
    exact hh ((F j.1).chart L x) (mem_iUnion.mpr ⟨j.1,(F j.1).chart_inside hL' hx⟩)
  · have hx : X.size = c.size := rfl
    have hy : Y.size = c.size := rfl
    rw [Coupling.defect,hx,hy,sub_self,zero_add,mul_zero]
    exact hδ.le

end Batch.Moving
end BerryTabor
