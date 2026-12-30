module

public import BerryTabor.RareDyadic
public import BerryTabor.RareLimits

@[expose] public section


/-!
# From a two-site estimate to a bound on the total pair error

The hypotheses concern only individual sites, the lattice coordinates in each
cube, and the change in the background energy along the last coordinate.
The counting, sum over shells, and sum over cubes are proved here.
-/

open Filter MeasureTheory Finset
open scoped Topology

noncomputable section

namespace BerryTabor.Rare

/-- Transverse labels, vertical labels, background energy and distances.
The action dimension is n + 2. -/
structure Lattice (Q I : Type) (n : ℕ) where
  active : Q → Finset I
  x : Q → I → Fin (n+1) → ℤ
  z : Q → I → ℤ
  H : Q → I → ℝ
  δ : Q → I → I → ℝ
  inj : ∀ q, ∀ i ∈ active q, ∀ j ∈ active q, x q i = x q j → z q i = z q j → i = j

namespace Lattice

variable {Q I : Type} {n : ℕ} (L : Lattice Q I n)

/-- An upper bound on the site mass in all retained cubes. -/
def siteMass [Fintype Q] (h : ℝ) : ℝ :=
  ∑ q, ((L.active q).card : ℝ) * h ^ (n + 2)

/-- A finite-difference version of the longitudinal derivative condition,
and metric bounds in the action chart. -/
structure Regular (h r m : ℝ) : Prop where
  separation : ∀ q, ∀ i ∈ L.active q, ∀ j ∈ L.active q, j ≠ i →
    h ≤ L.δ q i j ∧ L.δ q i j ≤ r
  transverse : ∀ q, ∀ i ∈ L.active q, ∀ j ∈ L.active q, j ≠ i →
    ∀ k, h * |(L.x q j k : ℝ) - L.x q i k| ≤ L.δ q i j
  vertical : ∀ q, ∀ i ∈ L.active q, ∀ j ∈ L.active q,
    h * |(L.z q i : ℝ) - L.z q j| ≤ r
  slope : ∀ q, ∀ i ∈ L.active q, ∀ j ∈ L.active q, L.x q i = L.x q j →
    m * (h * |(L.z q i : ℝ) - L.z q j|) ≤ |L.H q i - L.H q j|

/-- Site mass of an individual cube. -/
theorem cube_mass_le {h r m : ℝ} (hh : 0 < h) (hr : h ≤ r) (hg : L.Regular h r m) (q : Q) :
    ((L.active q).card : ℝ) * h ^ (n + 2) ≤ (3 * r) ^ (n + 2) := by
  have hr' := hh.le.trans hr
  rcases (L.active q).eq_empty_or_nonempty with hem | ⟨i, hi⟩
  · rw [hem, card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hbox (j : I) (hj : j ∈ L.active q) (k : Fin (n+1)) :
      h * |(L.x q j k : ℝ) - L.x q i k| ≤ r := by
    by_cases hji : j = i
    · simp [hji, hr']
    exact (hg.transverse q i hi j hj hji k).trans (hg.separation q i hi j hj hji).2
  have hc := Grid.slice_mass (L.active q) (L.x q) (L.z q) (L.x q i) hh hr hr' (L.inj q)
    hbox (fun j hj k hk _ => hg.vertical q j hj k hk)
  refine hc.trans ?_
  rw [show n+2 = (n+1)+1 by rfl, pow_succ _ (n+1)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hr]) (by positivity)

theorem siteMass_le [Fintype Q] {h r m : ℝ} (hh : 0 < h) (hr : h ≤ r)
    (hg : L.Regular h r m) :
    L.siteMass h ≤ (Fintype.card Q : ℝ) * (3 * r) ^ (n + 2) := by
  have hb := sum_le_sum (s := (univ : Finset Q)) fun q _ => L.cube_mass_le hh hr hg q
  simpa [siteMass] using hb

/-- Bound the sum of all partners of a fixed first site in one cube. -/
theorem partner_sum_le [DecidableEq I] (q : Q) (i : I) (hi : i ∈ L.active q)
    (w : I → ℝ) (N : ℕ) {h A r m C D : ℝ}
    (hh : 0 < h) (hA : 0 < A) (hr : 0 < r) (hr' : r ≤ 1) (hm : 0 < m)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : Grid.radius r N < h)
    (hg : L.Regular h r m)
    (hw : ∀ j ∈ L.active q, j ≠ i → 0 < w j →
      |L.H q j - L.H q i| ≤ C * A * L.δ q i j ∧
      w j ≤ D * (h ^ (n + 2)) ^ 2 / (A * L.δ q i j)) :
    (∑ j ∈ (L.active q).erase i, w j) ≤
      2 * D * (3 ^ (n+1) * (4 * C / m + 1)) * h ^ (n + 2) *
        (2 * r ^ (n+1) + N * (h / A)) := by
  refine Grid.dyadic_weight_le _ (L.δ q i) w n N hh hA hr hr' (by positivity)
    (by positivity) hD hN ?_ ?_ ?_
  · intro j hj _
    exact hg.separation q i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  · intro S hS
    let s := Grid.annulus ((L.active q).erase i) (L.δ q i) w S
    have mem (j : I) (hj : j ∈ s) :
        j ∈ L.active q ∧ j ≠ i ∧ 0 < w j ∧ L.δ q i j ≤ S := by
      obtain ⟨h₁, h₂, _, h₃⟩ := mem_filter.mp hj
      exact ⟨(mem_erase.mp h₁).2, (mem_erase.mp h₁).1, h₂, h₃⟩
    refine Grid.energy_slice_mass s (L.x q) (L.z q) (L.H q) (L.x q i) (L.H q i)
      hh hS hA.le hC hm ?_ ?_ ?_ ?_
    · exact fun j hj k hk => L.inj q j (mem j hj).1 k (mem k hk).1
    · intro j hj k
      obtain ⟨h₁,h₂,_,h₃⟩ := mem j hj
      exact (hg.transverse q i hi j h₁ h₂ k).trans h₃
    · exact fun j hj k hk => hg.slope q j (mem j hj).1 k (mem k hk).1
    · intro j hj
      obtain ⟨h₁,h₂,h₃,h₄⟩ := mem j hj
      exact (hw j h₁ h₂ h₃).1.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  · intro j hj hj'
    exact (hw j (mem_erase.mp hj).2 (mem_erase.mp hj).1 hj').2

end Lattice

namespace Experiment

variable {E : Type*} [MeasurableSpace E] (X : Experiment E) (ν : Measure E)
    [IsFiniteMeasure ν] {n : ℕ} (L : Lattice X.Q X.I n)

/-- Removing test labels padded by zero preserves the pair sum exactly. -/
lemma pairError_eq_active
    (hs : ∀ q i j, j ≠ i → 0 < X.collision ν q i j → i ∈ L.active q ∧ j ∈ L.active q) :
    X.pairError ν = ∑ q, ∑ i ∈ L.active q, ∑ j ∈ (L.active q).erase i, X.collision ν q i j := by
  rw [X.pairError_eq]
  refine sum_congr rfl fun q _ => ?_
  have hi : (∑ i ∈ L.active q, ∑ j ∈ univ.erase i, X.collision ν q i j) =
      ∑ i, ∑ j ∈ univ.erase i, X.collision ν q i j := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hni
    refine sum_eq_zero fun j hj => le_antisymm (le_of_not_gt ?_) (X.collision_nonneg ν q i j)
    exact fun h => hni (hs q i j (mem_erase.mp hj).1 h).1
  rw [← hi]
  refine sum_congr rfl fun i _ => Eq.symm ?_
  refine sum_subset (erase_subset_erase i (subset_univ _)) ?_
  intro j hj hnj
  have hn := (mem_erase.mp hj).1
  refine le_antisymm (le_of_not_gt ?_) (X.collision_nonneg ν q i j)
  exact fun h => hnj (mem_erase.mpr ⟨hn, (hs q i j hn h).2⟩)

/-- The full pair bound after summing over first sites. -/
theorem pairError_le (N : ℕ) {h A r m C D : ℝ}
    (hh : 0 < h) (hA : 0 < A) (hr : 0 < r) (hr' : r ≤ 1) (hm : 0 < m)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : Grid.radius r N < h)
    (hg : L.Regular h r m)
    (hs : ∀ q i j, j ≠ i → 0 < X.collision ν q i j → i ∈ L.active q ∧ j ∈ L.active q)
    (hw : ∀ q, ∀ i ∈ L.active q, ∀ j ∈ L.active q, j ≠ i → 0 < X.collision ν q i j →
      |L.H q j - L.H q i| ≤ C * A * L.δ q i j ∧
      X.collision ν q i j ≤ D * (h ^ (n + 2)) ^ 2 / (A * L.δ q i j)) :
    X.pairError ν ≤ 2 * D * (3 ^ (n+1) * (4 * C / m + 1)) * L.siteMass h *
        (2 * r ^ (n+1) + N * (h / A)) := by
  rw [X.pairError_eq_active ν L hs]
  unfold Lattice.siteMass
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun q _ => ?_
  refine (sum_le_sum (s := L.active q) (fun i hi =>
    L.partner_sum_le q i hi (X.collision ν q i) N hh hA hr hr' hm hC hD hN hg
      (hw q i hi))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

end Experiment

/-- All input bounds for one exposed finite grid. No count or sum over
candidate partners is among these hypotheses. -/
structure PairData {E : Type*} [MeasurableSpace E] (X : Experiment E) (ν : Measure E)
    (n N : ℕ) (h A r m C D V : ℝ) where
  grid : Lattice X.Q X.I n
  h_pos : 0 < h
  A_pos : 0 < A
  r_pos : 0 < r
  r_le : r ≤ 1
  depth : Grid.radius r N < h
  regular : grid.Regular h r m
  volume : grid.siteMass h ≤ V
  support : ∀ q i j, j ≠ i → 0 < X.collision ν q i j → i ∈ grid.active q ∧ j ∈ grid.active q
  two_site : ∀ q, ∀ i ∈ grid.active q, ∀ j ∈ grid.active q, j ≠ i →
    0 < X.collision ν q i j →
      |grid.H q j - grid.H q i| ≤ C * A * grid.δ q i j ∧
      X.collision ν q i j ≤ D * (h ^ (n + 2)) ^ 2 / (A * grid.δ q i j)

namespace PairData

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
    {n N : ℕ} {h A r m C D V : ℝ}

theorem bound {X : Experiment E} (T : PairData X ν n N h A r m C D V)
    (hm : 0 < m) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    X.pairError ν ≤ 2 * D * (3 ^ (n+1) * (4 * C / m + 1)) * V *
      (2 * r ^ (n+1) + N * (h / A)) := by
  have hh := T.h_pos
  have hA := T.A_pos
  have hr := T.r_pos
  refine (X.pairError_le ν T.grid N hh hA hr T.r_le hm hC hD T.depth T.regular
    T.support T.two_site).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left T.volume (by positivity))
    (by positivity)

/-- The dyadic pair estimate tends to zero, also for n = 0 (dimension two). -/
theorem pairError_tendsto {α : Type*} {l : Filter α} {Y : α → Experiment E}
    {depth : α → ℕ} {step amplitude width : α → ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (T : ∀ᶠ a in l, Nonempty (PairData (Y a) ν n (depth a) (step a) (amplitude a)
      (width a) m C D V))
    (hr : Tendsto width l (𝓝 0))
    (hs : Tendsto (fun a => (depth a : ℝ) * (step a / amplitude a)) l (𝓝 0)) :
    Tendsto (fun a => (Y a).pairError ν) l (𝓝 0) := by
  have hlim := (((hr.pow (n+1)).const_mul 2).add hs).const_mul
    (2 * D * (3 ^ (n+1) * (4 * C / m + 1)) * V)
  simp only [zero_pow (Nat.succ_ne_zero n), mul_zero, zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun a => (Y a).pairError_nonneg ν) ?_
  filter_upwards [T] with a ha
  obtain ⟨t⟩ := ha
  exact t.bound hm hC hD

end PairData
end BerryTabor.Rare
