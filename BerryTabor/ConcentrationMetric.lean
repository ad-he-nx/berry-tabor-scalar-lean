module

public import BerryTabor.ConcentrationWindowSeries

@[expose] public section


/-!
# A complete translation-invariant metric on smooth action functions

Compare derivatives through order n on the ball of radius n, truncating
the distance at 2⁻ⁿ. The supremum over n gives the smooth compact-open
topology. This metric is used only for the additive group of variations.
-/

noncomputable section

namespace BerryTabor.Cube

open Probe Filter MeasureTheory Set Topology
open Rare.Box (Point)
open scoped ContDiff

variable {d : ℕ}

instance : Add (Variation (Point d)) := ⟨translate⟩
instance : Neg (Variation (Point d)) := ⟨fun a => ⟨-a.val,a.smooth.neg⟩⟩

instance : AddCommGroup (Variation (Point d)) where
  add_assoc a b c := variation_eq (add_assoc a.val b.val c.val)
  zero_add a := variation_eq (zero_add a.val)
  add_zero a := variation_eq (add_zero a.val)
  add_comm a b := variation_eq (add_comm a.val b.val)
  neg_add_cancel a := variation_eq (neg_add_cancel a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem val_add (a b : Variation (Point d)) : (a + b).val = a.val + b.val := rfl
theorem val_sub (a b : Variation (Point d)) : (a - b).val = a.val - b.val := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; rfl

def readings (a b : Variation (Point d)) : Set ℝ :=
  insert 0 {t | ∃ n k : ℕ, k ≤ n ∧ ∃ x ∈ Metric.closedBall (0 : Point d) n,
    t = min (dyadic n) (dist (iteratedFDeriv ℝ k a.val x) (iteratedFDeriv ℝ k b.val x))}

def jetDist (a b : Variation (Point d)) : ℝ := sSup (readings a b)

private theorem read_bounded (a b : Variation (Point d)) : BddAbove (readings a b) := by
  refine ⟨1,?_⟩
  rintro t (rfl | ⟨n,k,hk,x,hx,rfl⟩)
  · norm_num
  · exact (min_le_left _ _).trans (dyadic_le_one n)

variable (a b c : Variation (Point d))

private theorem jetDist_nonneg : 0 ≤ jetDist a b :=
  le_csSup (read_bounded a b) (Set.mem_insert _ _)

private theorem read_le {n k : ℕ} (hk : k ≤ n) {x : Point d}
    (hx : x ∈ Metric.closedBall (0 : Point d) n) :
    min (dyadic n) (dist (iteratedFDeriv ℝ k a.val x) (iteratedFDeriv ℝ k b.val x)) ≤
      jetDist a b :=
  le_csSup (read_bounded a b) (.inr ⟨n,k,hk,x,hx,rfl⟩)

private theorem jetDist_le {t : ℝ} (ht : 0 ≤ t) (h : ∀ n k : ℕ, k ≤ n →
    ∀ x ∈ Metric.closedBall (0 : Point d) n,
      min (dyadic n) (dist (iteratedFDeriv ℝ k a.val x) (iteratedFDeriv ℝ k b.val x)) ≤ t) :
    jetDist a b ≤ t := by
  refine csSup_le (s := readings a b) ⟨0,Set.mem_insert _ _⟩ ?_
  rintro _ (rfl | ⟨n,k,hk,x,hx,rfl⟩)
  · exact ht
  exact h n k hk x hx

theorem jetDist_self : jetDist a a = 0 := by
  apply le_antisymm _ (jetDist_nonneg _ _)
  apply jetDist_le _ _ le_rfl
  intro n k hk x hx
  exact (min_le_right _ _).trans_eq (dist_self _)

theorem jetDist_comm : jetDist a b = jetDist b a := by
  have he (f g : Variation (Point d)) : jetDist f g ≤ jetDist g f := by
    refine jetDist_le _ _ (jetDist_nonneg _ _) fun n k hk x hx => ?_
    rw [dist_comm]
    exact read_le _ _ hk hx
  exact le_antisymm (he _ _) (he _ _)

theorem jetDist_triangle : jetDist a c ≤ jetDist a b + jetDist b c := by
  refine jetDist_le _ _ (add_nonneg (jetDist_nonneg _ _) (jetDist_nonneg _ _))
    fun n k hk x hx => ?_
  have h := add_le_add (read_le a b hk hx) (read_le b c hk hx)
  refine le_trans ?_ h
  have he := dist_triangle (iteratedFDeriv ℝ k a.val x) (iteratedFDeriv ℝ k b.val x)
    (iteratedFDeriv ℝ k c.val x)
  simp only [min_def]
  split_ifs <;>
    linarith [dyadic_pos n,dist_nonneg (x := iteratedFDeriv ℝ k a.val x)
      (y := iteratedFDeriv ℝ k b.val x),dist_nonneg (x := iteratedFDeriv ℝ k b.val x)
      (y := iteratedFDeriv ℝ k c.val x)]

private theorem gap (k : ℕ) (x : Point d) :
    dist (iteratedFDeriv ℝ k a.val x) (iteratedFDeriv ℝ k b.val x) =
      ‖iteratedFDeriv ℝ k (a - b).val x‖ := by
  rw [dist_eq_norm_sub,val_sub,iteratedFDeriv_sub (a.smooth.of_le (by simp))
    (b.smooth.of_le (by simp)),Pi.sub_apply]

theorem of_jetDist_lt {n : ℕ} (h : jetDist a b < dyadic n) : a - b ∈ window d n := by
  intro k hk x hx
  have he := (read_le a b hk hx).trans_lt h
  rw [gap,min_lt_iff] at he
  exact (he.resolve_left (lt_irrefl _)).le

theorem jetDist_le_of_window {n : ℕ} (h : a - b ∈ window d n) : jetDist a b ≤ dyadic n := by
  refine jetDist_le _ _ (dyadic_pos _).le fun m k hk x hx => ?_
  rcases le_total n m with hm | hm
  · exact (min_le_left _ _).trans (dyadic_antitone hm)
  rw [gap]
  exact (min_le_right _ _).trans (h k (hk.trans hm) x
    (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hm) hx))

theorem jet_open (s : Set (Variation (Point d))) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, jetDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    have hu : translate x ⁻¹' s ∈ 𝓝 0 := (translate_continuous x).continuousAt.preimage_mem_nhds
      (by change s ∈ 𝓝 (x + 0); rw [add_zero]; exact hs.mem_nhds hx)
    obtain ⟨n,hn⟩ := window_subset hu
    refine ⟨dyadic n,dyadic_pos n,fun y hy => ?_⟩
    rw [jetDist_comm] at hy
    have he : x + (y - x) ∈ s := hn (of_jetDist_lt y x hy)
    simpa only [add_sub_cancel] using he
  intro hs
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨ε,hε,he⟩ := hs x hx
  obtain ⟨n,hn⟩ := (dyadic_tendsto_zero.eventually (gt_mem_nhds hε)).exists
  have hc : Continuous (translate (-x)) := translate_continuous _
  have hh : translate (-x) ⁻¹' window d n ∈ 𝓝 x :=
    hc.continuousAt.preimage_mem_nhds
      (by change window d n ∈ 𝓝 (-x + x); rw [neg_add_cancel]; exact window_mem _ _)
  filter_upwards [hh] with y hy
  have hh' : y - x ∈ window d n := by
    rw [sub_eq_add_neg,add_comm]
    exact hy
  exact he y (by rw [jetDist_comm]; exact (jetDist_le_of_window y x hh').trans_lt hn)

theorem jetDist_eq_zero (h : jetDist a b = 0) : a = b := by
  by_contra hab
  obtain ⟨ε,hε,he⟩ := (jet_open {b}ᶜ).mp isClosed_singleton.isOpen_compl a hab
  exact he b (h.trans_lt hε) (mem_singleton _)

instance : MetricSpace (Variation (Point d)) :=
  .ofDistTopology jetDist jetDist_self jetDist_comm jetDist_triangle jet_open jetDist_eq_zero

instance : IsIsometricVAdd (Variation (Point d)) (Variation (Point d)) := by
  refine ⟨fun f => isometry_iff_dist_eq.mpr fun g h => ?_⟩
  change jetDist (f + g) (f + h) = jetDist g h
  simp only [jetDist,readings,gap,add_sub_add_left_eq_sub]

instance : IsTopologicalAddGroup (Variation (Point d)) := by
  let : Norm (Variation (Point d)) := ⟨dist 0⟩
  let : NormedAddCommGroup (Variation (Point d)) := NormedAddCommGroup.ofAddDist (fun _ => rfl)
    (fun x y z => (dist_add_left z x y).symm.le)
  infer_instance

end BerryTabor.Cube

