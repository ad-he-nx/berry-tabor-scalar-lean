module

public import BerryTabor.RareBox
public import BerryTabor.RareGrid
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section


/-!
# Shifted action labels on Jordan measurable domains

The labels are exactly the integer vectors whose shifted and scaled sites
belong to the domain. Filling their half-open cells proves the Weyl count
for every path of shifts, even unbounded or nonmeasurable ones. Only the
frontier can obstruct pointwise convergence of the filled sets.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace BerryTabor.Batch
open Rare.Box (Point Label site tile)

variable {d : ℕ} {O : Set (Point d)} {h : ℝ} {u : Point d}

theorem finite_ambient (hO : Bornology.IsBounded O) (hh : 0 < h) (u : Point d) :
    {k : Label d | site u h k ∈ O}.Finite := by
  obtain ⟨R,hR⟩ := hO.subset_closedBall 0
  let s := Fintype.piFinset (fun j => Rare.Grid.intBall 0 (R / h + |u j|))
  apply s.finite_toSet.subset
  intro k hk
  have hx : ‖site u h k‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hk
  refine Fintype.mem_piFinset.mpr fun j => Rare.Grid.mem_intBall ?_
  have hi := (norm_le_pi_norm (site u h k) j).trans hx
  rw [Real.norm_eq_abs,site, abs_mul, abs_of_pos hh, mul_comm] at hi
  rw [Int.cast_zero,sub_zero]
  have hi' := (le_div_iff₀ hh).mpr hi
  have hsub := abs_sub ((k j : ℝ) + u j) (u j)
  rw [add_sub_cancel_right] at hsub
  exact hsub.trans (add_le_add_left hi' _)

open scoped Classical in
def ambient (O : Set (Point d)) (h : ℝ) (u : Point d) : Finset (Label d) :=
  if hp : Bornology.IsBounded O ∧ 0 < h then (finite_ambient hp.1 hp.2 u).toFinset else ∅

theorem mem_ambient (hO : Bornology.IsBounded O) (hh : 0 < h) {k : Label d} :
    k ∈ ambient O h u ↔ site u h k ∈ O := by
  rw [ambient,dite_eq_left (And.intro hO hh), Set.Finite.mem_toFinset]
  rfl

namespace Ambient

def filled (O : Set (Point d)) (h : ℝ) (u : Point d) : Set (Point d) :=
  ⋃ k ∈ ambient O h u, tile (site u h k) h

lemma measurable (O : Set (Point d)) (h : ℝ) (u : Point d) : MeasurableSet (filled O h u) :=
  Finset.measurableSet_biUnion _ (fun _ _ => Rare.Box.tile_measurable _ _)

lemma volume_eq (O : Set (Point d)) (hh : 0 < h) (u : Point d) :
    volume.real (filled O h u) = h^d * ((ambient O h u).card : ℝ) := by
  have hd : (↑(ambient O h u) : Set (Label d)).PairwiseDisjoint (fun k => tile (site u h k) h) :=
    fun _ _ _ _ hne => disjoint_left.mpr fun _ hi hj => hne (Rare.Box.site_unique u hh hi hj)
  rw [filled, measureReal_biUnion_finset hd (fun _ _ => Rare.Box.tile_measurable _ _)
    (fun _ _ => (Rare.Box.tile_finite _ _).ne)]
  simp [Rare.Box.tile_volume _ hh.le, mul_comm]

lemma near (hh : 0 < h) {x y : Point d} (hx : x ∈ tile y h) : dist y x ≤ h := by
  refine (dist_pi_le_iff hh.le).mpr fun j => ?_
  rw [Real.dist_eq]
  exact Rare.Box.tile_offset hx j

lemma bound (hO : Bornology.IsBounded O) (u : ℝ → Point d) :
    ∃ B, MeasurableSet B ∧ volume B ≠ ∞ ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, filled O h (u h) ⊆ B := by
  obtain ⟨R,hR⟩ := hO.subset_closedBall 0
  refine ⟨Metric.closedBall (0 : Point d) (R+1), measurableSet_closedBall,
    (isCompact_closedBall _ _).measure_lt_top.ne, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h (hh : 0 < h) (hh' : h < 1)
  intro x hx
  obtain ⟨k,hk,hx'⟩ := mem_iUnion₂.mp hx
  have h₀ := Metric.mem_closedBall.mp (hR ((mem_ambient hO hh).mp hk))
  rw [Metric.mem_closedBall]
  have h₁ := near hh hx'
  rw [dist_comm] at h₁
  exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans hh'.le) h₀).trans_eq (add_comm _ _))

lemma off_frontier (hO : Bornology.IsBounded O) (u : ℝ → Point d)
    {x : Point d} (hx : x ∉ frontier O) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, x ∈ filled O h (u h) ↔ x ∈ interior O := by
  by_cases hi : x ∈ interior O
  · obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hr)]
      with h (hh : 0 < h) (hh' : h < r)
    obtain ⟨i,hi'⟩ := Rare.Box.site_exists (u h) hh x
    refine iff_of_true (mem_iUnion₂.mpr ⟨i, (mem_ambient hO hh).mpr ?_, hi'⟩) hi
    exact interior_subset (hs (Metric.mem_ball.mpr ((near hh hi').trans_lt hh')))
  have hc : x ∈ (closure O)ᶜ := fun ho => hx ⟨ho,hi⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hc
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hr)]
    with h (hh : 0 < h) (hh' : h < r)
  refine iff_of_false ?_ hi
  intro hy
  obtain ⟨i,hi',hy'⟩ := mem_iUnion₂.mp hy
  exact hs (Metric.mem_ball.mpr ((near hh hy').trans_lt hh'))
    (subset_closure ((mem_ambient hO hh).mp hi'))

end Ambient

theorem ambient_weyl (hO : Bornology.IsBounded O) (hJ : volume (frontier O) = 0)
    (u : ℝ → Point d) :
    Tendsto (fun h => h^d * ((ambient O h (u h)).card : ℝ)) (𝓝[>] (0:ℝ))
      (𝓝 (volume.real O)) := by
  obtain ⟨B,hB,hV,hs⟩ := Ambient.bound hO u
  have ha : ∀ᵐ x ∂volume, x ∉ frontier O := by simpa [ae_iff] using hJ
  have he : interior O =ᵐ[volume] O := by
    filter_upwards [ha] with x hx
    exact ⟨fun h => interior_subset h, fun h => by
      by_contra hn
      exact hx ⟨subset_closure h,hn⟩⟩
  have hc := tendsto_measure_of_ae_tendsto_indicator (As := fun h => Ambient.filled O h (u h))
    (𝓝[>] (0:ℝ)) isOpen_interior.measurableSet (fun _ => Ambient.measurable _ _ _)
    hB hV hs (ha.mono fun _ hx => Ambient.off_frontier hO u hx)
  rw [measure_congr he] at hc
  refine ((ENNReal.tendsto_toReal hO.measure_lt_top.ne).comp hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Ambient.volume_eq O hh _

end BerryTabor.Batch
