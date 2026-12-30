module

public import BerryTabor.RareAmbient
public import BerryTabor.RareFrontier

@[expose] public section


/-!
# Weyl count with a moving Hamiltonian

For each h we count exactly the shifted lattice points whose h-dependent
energy belongs to the prescribed band. A common bounded set for small
positive h provides domination. Everywhere except the limiting endpoint
levels, membership stabilizes on the whole cell. No convergence rate for
the perturbation, and no continuity of the shift, is needed.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

noncomputable section

namespace BerryTabor.Batch
open Rare.Box (Point partial₀ site)

variable {d : ℕ} {S : ℝ → Set (Point d)} {K : Set (Point d)}
    {J : Set ℝ} {a b : ℝ} {f : ℝ → Point d → ℝ}

namespace Ambient

lemma moving_bound (hK : Bornology.IsBounded K)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, S h ⊆ K) (u : ℝ → Point d) :
    ∃ B, MeasurableSet B ∧ volume B ≠ ⊤ ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, filled (S h) h (u h) ⊆ B := by
  obtain ⟨B,hB,hV,hb⟩ := bound hK u
  refine ⟨B,hB,hV,?_⟩
  filter_upwards [hb,hs,self_mem_nhdsWithin] with h hh hsub (hp : 0 < h)
  intro x hx
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
  exact hh (mem_iUnion₂.mpr ⟨i,(mem_ambient hK hp).mpr
    (hsub ((mem_ambient (hK.subset hsub) hp).mp hi)),hx'⟩)

lemma moving_membership (hf : Continuous (Function.uncurry f))
    (hK : Bornology.IsBounded K)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, f h ⁻¹' J ⊆ K)
    (u : ℝ → Point d) {x : Point d} (hx : f 0 x ∉ frontier J) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, x ∈ filled (f h ⁻¹' J) h (u h) ↔ x ∈ f 0 ⁻¹' J := by
  have he : ∀ᶠ z : ℝ × Point d in 𝓝 (0,x), f z.1 z.2 ∈ J ↔ f 0 x ∈ J := by
    have hc : Tendsto (Function.uncurry f) (𝓝 (0,x)) (𝓝 (f 0 x)) := hf.continuousAt
    by_cases h : f 0 x ∈ J
    · have h' : f 0 x ∈ interior J := by
        by_contra hn
        exact hx ⟨subset_closure h,hn⟩
      filter_upwards [hc.eventually (mem_interior_iff_mem_nhds.mp h')] with z hz
      exact iff_of_true hz h
    · have h' : f 0 x ∈ (closure J)ᶜ := fun ho => hx ⟨ho,fun hi => h (interior_subset hi)⟩
      filter_upwards [hc.eventually (isClosed_closure.isOpen_compl.mem_nhds h')] with z hz
      exact iff_of_false (fun h => hz (subset_closure h)) h
  obtain ⟨U,hU,V,hV,hv⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨r,hr,hV'⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [hs,self_mem_nhdsWithin, nhdsWithin_le_nhds hU,
    nhdsWithin_le_nhds (gt_mem_nhds hr)] with h hsub (hp : 0 < h) hu (hh : h < r)
  constructor
  · intro hm
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hm
    have hi' := hV' (Metric.mem_ball.mpr ((near hp hx').trans_lt hh))
    exact (hv (a := (h,site (u h) h i)) ⟨hu,hi'⟩).mp
      ((mem_ambient (hK.subset hsub) hp).mp hi)
  · intro hm
    obtain ⟨i,hi⟩ := Rare.Box.site_exists (u h) hp x
    have hi' := hV' (Metric.mem_ball.mpr ((near hp hi).trans_lt hh))
    exact mem_iUnion₂.mpr ⟨i,(mem_ambient (hK.subset hsub) hp).mpr
      ((hv (a := (h,site (u h) h i)) ⟨hu,hi'⟩).mpr hm),hi⟩

end Ambient

theorem moving_weyl_set (hf : Continuous (Function.uncurry f))
    (hK : Bornology.IsBounded K) (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, f h ⁻¹' J ⊆ K)
    (hJ : MeasurableSet J) (hnull : volume (f 0 ⁻¹' frontier J) = 0)
    (u : ℝ → Point d) :
    Tendsto (fun h => h^d * ((ambient (f h ⁻¹' J) h (u h)).card : ℝ)) (𝓝[>] (0:ℝ))
      (𝓝 (volume.real (f 0 ⁻¹' J))) := by
  have h₀ : Continuous (f 0) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B,hB,hV,hb⟩ := Ambient.moving_bound (S := fun h => f h ⁻¹' J) hK hs u
  have ha : ∀ᵐ x ∂volume, f 0 x ∉ frontier J := by
    simpa [ae_iff,preimage] using hnull
  have ht := tendsto_measure_of_ae_tendsto_indicator
    (As := fun h => Ambient.filled (f h ⁻¹' J) h (u h)) (𝓝[>] (0:ℝ))
    (h₀.measurable hJ) (fun _ => Ambient.measurable _ _ _) hB hV hb
    (ha.mono fun _ hx => Ambient.moving_membership hf hK hs u hx)
  have hv : volume (f 0 ⁻¹' J) ≠ ⊤ :=
    ne_top_of_le_ne_top hV (le_of_tendsto ht (hb.mono fun _ h => measure_mono h))
  refine ((ENNReal.tendsto_toReal hv).comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Ambient.volume_eq _ hh _

theorem moving_weyl (hf : Continuous (Function.uncurry f))
    (hK : Bornology.IsBounded K) (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, f h ⁻¹' Icc a b ⊆ K)
    (ha : volume (f 0 ⁻¹' {a}) = 0) (hb : volume (f 0 ⁻¹' {b}) = 0)
    (u : ℝ → Point d) :
    Tendsto (fun h => h^d * ((ambient (f h ⁻¹' Icc a b) h (u h)).card : ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 (volume.real (f 0 ⁻¹' Icc a b))) := by
  apply moving_weyl_set hf hK hs measurableSet_Icc _ u
  rcases le_or_gt a b with hab|hab
  · rw [frontier_Icc hab, ← Set.singleton_union, Set.preimage_union]
    exact measure_union_null ha hb
  · simp [Icc_eq_empty_of_lt hab]

theorem moving_weyl_of_ac (hf : Continuous (Function.uncurry f))
    (hK : Bornology.IsBounded K) (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, f h ⁻¹' Icc a b ⊆ K)
    (hac : (volume.restrict (f 0 ⁻¹' Icc a b)).map (f 0) ≪ volume)
    (u : ℝ → Point d) :
    Tendsto (fun h => h^d * ((ambient (f h ⁻¹' Icc a b) h (u h)).card : ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 (volume.real (f 0 ⁻¹' Icc a b))) := by
  apply moving_weyl_set hf hK hs measurableSet_Icc _ u
  have h₀ : Continuous (f 0) := hf.comp (continuous_const.prodMk continuous_id)
  have hi : f 0 ⁻¹' frontier (Icc a b) ⊆ f 0 ⁻¹' Icc a b :=
    preimage_mono (frontier_subset_closure.trans_eq isClosed_Icc.closure_eq)
  rw [← Set.inter_eq_left.mpr hi, ← Measure.restrict_apply
    (h₀.measurable isClosed_frontier.measurableSet),
    ← Measure.map_apply h₀.measurable isClosed_frontier.measurableSet]
  apply hac
  rcases le_or_gt a b with hab|hab
  · rw [frontier_Icc hab]
    exact ((finite_singleton b).insert a).measure_zero _
  · simp [Icc_eq_empty_of_lt hab]

theorem moving_weyl_regular [NeZero d] (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hK : Bornology.IsBounded K) (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, f h ⁻¹' Icc a b ⊆ K)
    (hne : ∀ᵐ x ∂volume.restrict (f 0 ⁻¹' Icc a b), partial₀ (f 0) x ≠ 0)
    (u : ℝ → Point d) :
    Tendsto (fun h => h^d * ((ambient (f h ⁻¹' Icc a b) h (u h)).card : ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 (volume.real (f 0 ⁻¹' Icc a b))) := by
  have h₀ : ContDiff ℝ ∞ (f 0) := hf.comp (contDiff_const.prodMk contDiff_id)
  exact moving_weyl_of_ac hf.continuous hK hs (projection_ac_of_restrict h₀ hne) u

end BerryTabor.Batch
