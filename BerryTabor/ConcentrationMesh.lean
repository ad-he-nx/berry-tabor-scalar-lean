module

public import BerryTabor.Concentration
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
# Explicit dyadic meshes

For scale j the continuum interval is (2^(-j-1), 2^(-j)]. The construction
rounds upward, keeping a point in the same interval including when it lies
on the right endpoint. Shift coordinates use a separate mesh of [0,1].
-/

open Filter MeasureTheory
open scoped Topology

namespace BerryTabor

noncomputable section

/-- The upper endpoint of the j-th dyadic interval. -/
def dyadic (j : ℕ) : ℝ := 1 / (2 : ℝ)^j

theorem dyadic_pos (j : ℕ) : 0 < dyadic j := by unfold dyadic; positivity

theorem dyadic_antitone : Antitone dyadic :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem dyadic_le_one (j : ℕ) : dyadic j ≤ 1 := by
  simpa [dyadic] using dyadic_antitone (Nat.zero_le j)

theorem two_mul_dyadic_succ (j : ℕ) : 2 * dyadic (j+1) = dyadic j := by
  unfold dyadic
  rw [pow_succ]
  ring

theorem dyadic_tendsto_zero : Tendsto dyadic atTop (𝓝 0) := by
  unfold dyadic
  simpa only [one_div_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num))

theorem exists_small_dyadic {h : ℝ} (hh : 0 < h) : ∃ n, dyadic n < h :=
  (dyadic_tendsto_zero.eventually (gt_mem_nhds hh)).exists

/-- The unique shell index for 0 < h ≤ 1. Its value for h outside (0,1]
is immaterial. -/
def dyadicScale (h : ℝ) : ℕ :=
  if hh : 0 < h then Nat.find (exists_small_dyadic hh) - 1 else 0

def dyadicBand (j : ℕ) : Set ℝ := Set.Ioc (dyadic (j+1)) (dyadic j)

theorem dyadicScale_mem {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    h ∈ dyadicBand (dyadicScale h) := by
  unfold dyadicScale
  rw [dite_eq_left hh]
  let n := Nat.find (exists_small_dyadic hh)
  have hn : dyadic n < h := Nat.find_spec (exists_small_dyadic hh)
  have hn' : 0 < n := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle] at hn
    simp [dyadic] at hn
    exact (not_lt.mpr hh') hn
  change dyadic (n - 1 + 1) < h ∧ h ≤ dyadic (n - 1)
  exact ⟨by rwa [Nat.sub_add_cancel hn'], le_of_not_gt
    (Nat.find_min (exists_small_dyadic hh) (m := n - 1) (show n - 1 < n by omega))⟩

theorem dyadicScale_tendsto : Tendsto dyadicScale (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun N => (nhdsGT_basis _).eventually_iff.2 ⟨dyadic N, dyadic_pos _, ?_⟩
  intro h hh
  have hb := dyadicScale_mem hh.1 (hh.2.le.trans (dyadic_le_one _))
  by_contra! hlt
  exact (not_le_of_gt hb.1) (hh.2.le.trans (dyadic_antitone hlt))

/-- The mesh width is 2^(-j(d+2)). -/
def meshCount (d j : ℕ) : ℕ := 2^(j*(d+2))

def meshWidth (d j : ℕ) : ℝ := 1 / (meshCount d j : ℝ)

def unitMesh (d j : ℕ) : Finset ℝ :=
  (Finset.Ioc 0 (meshCount d j)).image (fun k : ℕ => (k : ℝ) / (meshCount d j : ℝ))

theorem meshCount_pos (d j : ℕ) : 0 < meshCount d j := by unfold meshCount; positivity

theorem unitMesh_card_le (d j : ℕ) : (unitMesh d j).card ≤ meshCount d j :=
  Finset.card_image_le.trans (by simp)

theorem unitMesh_subset {x : ℝ} {d j : ℕ} (hx : x ∈ unitMesh d j) :
    x ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hk0, hkN⟩ := Finset.mem_Ioc.mp hk
  have hN : 0 < (meshCount d j : ℝ) := Nat.cast_pos.mpr (meshCount_pos d j)
  exact ⟨div_pos (by positivity) hN, (div_le_one hN).mpr (Nat.cast_le.mpr hkN)⟩

/-- Rounding uses max(1, ceil(xN)), to omit zero from the mesh and still
cover x = 0 within one mesh width. -/
theorem unitMesh_covers (d j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ y ∈ unitMesh d j, x ≤ y ∧ y - x ≤ meshWidth d j := by
  let N := meshCount d j
  have hn : 0 < N := meshCount_pos d j
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  let k := max 1 ⌈x * N⌉₊
  have hk : k ∈ Finset.Ioc 0 N := Finset.mem_Ioc.mpr
    ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
      max_le hn (Nat.ceil_le.mpr (mul_le_of_le_one_left hn'.le hx.2))⟩
  refine ⟨(k : ℝ) / N, Finset.mem_image.mpr ⟨k, hk, rfl⟩, ?_, ?_⟩
  · exact (le_div_iff₀ hn').mpr
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  · have h : (k : ℝ) ≤ x * N + 1 := by
      unfold k
      rw [Nat.cast_max, Nat.cast_one]
      have h0 := mul_nonneg hx.1 hn'.le
      exact max_le (by linarith) (Nat.ceil_lt_add_one h0).le
    change (k : ℝ) / N - x ≤ 1 / N
    rw [sub_le_iff_le_add, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith

/-- Lift the unit mesh into a single half-open dyadic interval. -/
def shellMesh (d j : ℕ) : Finset ℝ :=
  (unitMesh d j).image (fun x => dyadic (j+1) * (1+x))

theorem shellMesh_subset {x : ℝ} {d j : ℕ} (hx : x ∈ shellMesh d j) :
    x ∈ dyadicBand j := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hy0, hy1⟩ := unitMesh_subset hy
  have hr := dyadic_pos (j+1)
  exact ⟨by nlinarith, by nlinarith [two_mul_dyadic_succ j]⟩

theorem shellMesh_covers (d : ℕ) {j : ℕ} {h : ℝ} (hh : h ∈ dyadicBand j) :
    ∃ x ∈ shellMesh d j, h ≤ x ∧ x - h ≤ meshWidth d j := by
  let r := dyadic (j+1)
  have hr : 0 < r := dyadic_pos _
  have hx : h/r - 1 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr ((one_le_div hr).mpr hh.1.le)
    · rw [sub_le_iff_le_add, div_le_iff₀ hr]
      simpa only [one_add_one_eq_two, r, two_mul_dyadic_succ] using hh.2
  obtain ⟨y, hy, hlo, hhi⟩ := unitMesh_covers d j hx
  refine ⟨r * (1+y), Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hr] at hlo
    nlinarith
  · have hdiff : r * (1+y) - h = r * (y - (h/r - 1)) := by field_simp; ring
    rw [hdiff]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hlo) (dyadic_le_one _)).trans hhi

theorem meshWidth_le {j : ℕ} {h : ℝ} (d : ℕ) (hh : h ∈ dyadicBand j) :
    meshWidth d j ≤ (2 * h)^(d+2) := by
  have hh' : dyadic j ≤ 2 * h := by
    rw [← two_mul_dyadic_succ j]
    exact mul_le_mul_of_nonneg_left hh.1.le (by norm_num)
  unfold meshWidth meshCount
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ (dyadic_pos _).le hh' _

theorem meshCount_le_exp (d j : ℕ) :
    (meshCount d j : ℝ) ≤ Real.exp (((d : ℝ) + 2) * j) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  unfold meshCount
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (pow_le_pow_left₀ (by norm_num) h2 (j*(d+2))).trans
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  push_cast
  ring

theorem shellMesh_card_le (d j : ℕ) : (shellMesh d j).card ≤ meshCount d j :=
  Finset.card_image_le.trans (unitMesh_card_le d j)

theorem exponential_shellMesh (d : ℕ) : ExponentialMesh (shellMesh d) :=
  ⟨(d : ℝ) + 2, Eventually.of_forall fun j =>
    (Nat.cast_le.mpr (shellMesh_card_le d j)).trans (meshCount_le_exp d j)⟩

/-- Mesh for the parameter and m independent lattice-shift coordinates. -/
def shiftedMesh (d m j : ℕ) : Finset (ℝ × (Fin m → ℝ)) :=
  shellMesh d j ×ˢ Fintype.piFinset (fun _ : Fin m => unitMesh d j)

theorem exponential_shiftedMesh (d m : ℕ) : ExponentialMesh (shiftedMesh d m) := by
  refine ⟨((m : ℝ)+1) * ((d : ℝ)+2), Eventually.of_forall fun j => ?_⟩
  have hc : (shiftedMesh d m j).card ≤ (meshCount d j)^(m+1) := by
    rw [shiftedMesh, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, pow_succ, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (unitMesh_card_le d j) m)
      (shellMesh_card_le d j)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (meshCount_le_exp d j) (m+1)).trans
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  push_cast
  ring

theorem shiftedMesh_covers (d : ℕ) {m j : ℕ} {h : ℝ} (hh : h ∈ dyadicBand j)
    {θ : Fin m → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p ∈ shiftedMesh d m j, |p.1 - h| ≤ meshWidth d j ∧
      ∀ i, |p.2 i - θ i| ≤ meshWidth d j := by
  obtain ⟨x, hx, hx0, hx1⟩ := shellMesh_covers d hh
  choose y hy hy' using fun i => unitMesh_covers d j (hθ i)
  refine ⟨(x, y), Finset.mem_product.mpr ⟨hx, Fintype.mem_piFinset.mpr hy⟩, ?_, ?_⟩
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hx0)] using hx1
  · intro i
    simpa only [abs_of_nonneg (sub_nonneg.mpr (hy' i).1)] using (hy' i).2


theorem dyadicScale_eq {j : ℕ} {h : ℝ} (hh : h ∈ dyadicBand j) :
    dyadicScale h = j := by
  have hh' := dyadicScale_mem ((dyadic_pos _).trans hh.1) (hh.2.trans (dyadic_le_one _))
  apply le_antisymm
  · by_contra! h
    exact (not_le_of_gt hh.1) (hh'.2.trans (dyadic_antitone h))
  · by_contra! h
    exact (not_le_of_gt hh'.1) (hh.2.trans (dyadic_antitone h))

theorem eventually_shell {P : ℝ → Prop} (d : ℕ) (hP : ∀ᶠ h in 𝓝[>] 0, P h) :
    ∀ᶠ j in atTop, ∀ x ∈ shellMesh d j, P x := by
  obtain ⟨r, hr, hp⟩ := (nhdsGT_basis _).eventually_iff.mp hP
  filter_upwards [dyadic_tendsto_zero.eventually (gt_mem_nhds hr)] with j hj
  intro x hx
  have hb := shellMesh_subset hx
  exact hp ⟨(dyadic_pos _).trans hb.1, hb.2.trans_lt hj⟩

theorem round_exists (d : ℕ) (h : ℝ) :
    ∃ x : ℝ, (0 < h → h ≤ 1 → x ∈ shellMesh d (dyadicScale h) ∧ h ≤ x ∧
        x - h ≤ meshWidth d (dyadicScale h)) ∧
      (h ∈ shellMesh d (dyadicScale h) → x = h) := by
  by_cases hm : h ∈ shellMesh d (dyadicScale h)
  · refine ⟨h, fun _ _ => ⟨hm, le_rfl, ?_⟩, fun _ => rfl⟩
    rw [sub_self]
    unfold meshWidth
    positivity
  by_cases hg : 0 < h ∧ h ≤ 1
  · obtain ⟨x, hx, hx'⟩ := shellMesh_covers d (dyadicScale_mem hg.1 hg.2)
    exact ⟨x, fun _ _ => ⟨hx, hx'⟩, fun hy => (hm hy).elim⟩
  · exact ⟨h, fun h₀ h₁ => (hg ⟨h₀,h₁⟩).elim, fun _ => rfl⟩

/-- Select a nearby mesh point, keeping every mesh point fixed. -/
def meshPoint (d : ℕ) (h : ℝ) : ℝ := (round_exists d h).choose

theorem meshPoint_of_mem {j d : ℕ} {x : ℝ} (hx : x ∈ shellMesh d j) :
    meshPoint d x = x :=
  (round_exists d x).choose_spec.2 (by rwa [dyadicScale_eq (shellMesh_subset hx)])

theorem meshPoint_eventually (d : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), meshPoint d h ∈ shellMesh d (dyadicScale h) ∧
      h ≤ meshPoint d h ∧ meshPoint d h - h ≤ meshWidth d (dyadicScale h) :=
  (nhdsGT_basis _).eventually_iff.2 ⟨1, zero_lt_one,
    fun h hh => (round_exists d h).choose_spec.1 hh.1 hh.2.le⟩

theorem meshPoint_tendsto (d : ℕ) : Tendsto (meshPoint d) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_def.2 fun s hs => ?_
  filter_upwards [dyadicScale_tendsto.eventually
    (eventually_shell d (eventually_mem_set.mpr hs)), meshPoint_eventually d] with h hh hp
  exact hh _ hp.1

theorem meshPoint_error (d : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), h ≤ meshPoint d h ∧ meshPoint d h - h ≤ (2*h)^(d+2) := by
  filter_upwards [meshPoint_eventually d, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with h hh h₀ h₁
  exact ⟨hh.2.1, hh.2.2.trans (meshWidth_le d (dyadicScale_mem h₀ (le_of_lt h₁)))⟩

end

end BerryTabor
