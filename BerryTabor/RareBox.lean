module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Shifted lattice cells in a core

A site is the lower corner of a half-open h-cell. Intersecting with the
closed core retains disjointness. A strip on the opposite face may be
uncovered, and is charged to the discarded volume.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare.Box

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Label (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

def shift (x : Point d) (r : ℝ) : Point d := fun k => x k + r
def core (x : Point d) (r : ℝ) := Icc x (shift x r)
def tile (x : Point d) (h : ℝ) := univ.pi (fun i => Ico (x i) (x i + h))
def site (θ : Point d) (h : ℝ) (i : Label d) : Point d := fun k => h * ((i k : ℝ) + θ k)

lemma core_volume (x : Point d) {r : ℝ} (hr : 0 ≤ r) : volume.real (core x r) = r^d := by
  have he : x ≤ shift x r := fun k => le_add_of_nonneg_right hr
  rw [Measure.real_def,core,Real.volume_Icc_pi_toReal he]
  simp [shift]

lemma core_finite (x : Point d) (r : ℝ) : volume (core x r) < ⊤ :=
  isCompact_Icc.measure_lt_top

lemma tile_volume (x : Point d) {h : ℝ} (hh : 0 ≤ h) : volume.real (tile x h) = h^d := by
  have he : x ≤ shift x h := fun k => le_add_of_nonneg_right hh
  rw [Measure.real_def]
  exact (Real.volume_pi_Ico_toReal he).trans (by simp [shift])

lemma tile_measurable (x : Point d) (h : ℝ) : MeasurableSet (tile x h) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

lemma tile_subset_core (x : Point d) (h : ℝ) : tile x h ⊆ core x h := by
  intro y hy
  exact ⟨fun k => (hy k (mem_univ _)).1,fun k => (hy k (mem_univ _)).2.le⟩

lemma tile_finite (x : Point d) (h : ℝ) : volume (tile x h) < ⊤ :=
  (measure_mono (tile_subset_core x h)).trans_lt (core_finite _ _)

lemma tile_offset {x y : Point d} {h : ℝ} (hy : y ∈ tile x h) (k : Fin d) : |x k - y k| ≤ h := by
  obtain ⟨hl,hr⟩ := hy k (mem_univ _)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

lemma site_unique (θ : Point d) {h : ℝ} (hh : 0 < h) {i j : Label d} {y : Point d}
    (hi : y ∈ tile (site θ h i) h) (hj : y ∈ tile (site θ h j) h) : i = j := by
  have hu {s t : Label d} (hs : y ∈ tile (site θ h s) h)
      (ht : y ∈ tile (site θ h t) h) (k : Fin d) : s k ≤ t k := by
    by_contra! hlt
    have hg : (t k : ℝ) + 1 ≤ s k := by exact_mod_cast (show t k + 1 ≤ s k by omega)
    have h1 := (hs k (mem_univ _)).1
    have h2 := (ht k (mem_univ _)).2
    unfold site at h1 h2
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hg hh.le]
  exact funext fun k => le_antisymm (hu hi hj k) (hu hj hi k)

lemma site_exists (θ : Point d) {h : ℝ} (hh : 0 < h) (y : Point d) :
    ∃ i : Label d, y ∈ tile (site θ h i) h := by
  refine ⟨fun k => ⌊y k / h - θ k⌋, fun k _ => ?_⟩
  have h1 := (le_div_iff₀ hh).mp (le_sub_iff_add_le.mp (Int.floor_le (y k / h - θ k)))
  have h2 := (div_lt_iff₀ hh).mp (sub_lt_iff_lt_add.mp (Int.lt_floor_add_one (y k / h - θ k)))
  unfold site
  constructor <;> linarith only [h1,h2]

lemma extended {x y z : Point d} {h r : ℝ} (hy : y ∈ core x r) (hz : z ∈ tile y h) :
    z ∈ core x (r+h) := by
  refine ⟨fun k => (hy.1 k).trans (hz k (mem_univ _)).1, fun k => ?_⟩
  have h1 := hy.2 k
  have h2 := (hz k (mem_univ _)).2
  unfold shift at *
  linarith

lemma contracted {x y z : Point d} {h r : ℝ} (hy : y ∈ core (shift x h) (r-h))
    (hz : y ∈ tile z h) : z ∈ core x r := by
  constructor <;> intro k <;>
    have h1 := hy.1 k <;> have h2 := hy.2 k <;>
    obtain ⟨h3,h4⟩ := hz k (mem_univ _) <;>
    unfold shift at * <;> linarith

/-- The active labels represent precisely the shifted sites of a closed
cube. The index type can be shared by all cubes in one experiment. -/
structure Patch (I : Type*) (s : Finset I) (d : ℕ) (h r : ℝ) where
  x : Point d
  θ : Point d
  label : I → Label d
  inj : InjOn label s
  inside : ∀ i ∈ s, site θ h (label i) ∈ core x r
  complete : ∀ z, site θ h z ∈ core x r → ∃ i ∈ s, label i = z

namespace Patch

variable {I : Type*} {s : Finset I} {h r : ℝ} (P : Patch I s d h r)

def point (i : I) := site P.θ h (P.label i)

def full (i : I) := tile (P.point i) h

def clipped (i : I) := P.full i ∩ core P.x r

def discarded (i : I) := P.full i \ core P.x r

def region := ⋃ i ∈ s, P.clipped i

lemma full_disjoint (hh : 0 < h) : PairwiseDisjoint (↑s : Set I) P.full := by
  intro i hi j hj hne
  exact disjoint_left.mpr fun _ hy hz => hne (P.inj hi hj (site_unique P.θ hh hy hz))

lemma disjoint (hh : 0 < h) : PairwiseDisjoint (↑s : Set I) P.clipped :=
  fun _ hi _ hj hne => (P.full_disjoint hh hi hj hne).mono inter_subset_left inter_subset_left

lemma disjoint_discarded (hh : 0 < h) : PairwiseDisjoint (↑s : Set I) P.discarded :=
  fun _ hi _ hj hne => (P.full_disjoint hh hi hj hne).mono sdiff_subset sdiff_subset

lemma measurable (i : I) : MeasurableSet (P.clipped i) :=
  (tile_measurable _ _).inter measurableSet_Icc

lemma measurable_discarded (i : I) : MeasurableSet (P.discarded i) :=
  (tile_measurable _ _).diff measurableSet_Icc

lemma finite (i : I) : volume (P.clipped i) < ⊤ :=
  (measure_mono inter_subset_left).trans_lt (tile_finite _ _)

lemma finite_discarded (i : I) : volume (P.discarded i) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt (tile_finite _ _)

lemma region_measurable : MeasurableSet P.region :=
  Finset.measurableSet_biUnion _ (fun i _ => P.measurable i)

lemma region_subset : P.region ⊆ core P.x r := by
  intro y hy
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hy
  exact hi.2

lemma region_volume (hh : 0 < h) :
    volume.real P.region = ∑ i ∈ s, volume.real (P.clipped i) :=
  measureReal_biUnion_finset (P.disjoint hh) (fun i _ => P.measurable i) (fun i _ => (P.finite i).ne)

lemma area (hh : 0 < h) (hr : 0 ≤ r) : (∑ i ∈ s, volume.real (P.clipped i)) ≤ r^d := by
  rw [← P.region_volume hh, ← core_volume P.x hr]
  exact measureReal_mono P.region_subset (core_finite _ _).ne

lemma lost_volume (hh : 0 < h) (i : I) :
    |h^d - volume.real (P.clipped i)| = volume.real (P.discarded i) := by
  have he := measureReal_sdiff_add_inter (μ := volume) (s := P.full i)
    (t := core P.x r) measurableSet_Icc (tile_finite _ _).ne
  change volume.real (P.discarded i) + volume.real (P.clipped i) = volume.real (P.full i) at he
  rw [full,tile_volume _ hh.le] at he
  rw [← he,add_sub_cancel_right, abs_of_nonneg measureReal_nonneg]

lemma face (hh : 0 < h) (hr : 0 ≤ r) :
    (∑ i ∈ s, |h^d - volume.real (P.clipped i)|) ≤ (r+h)^d - r^d := by
  simp_rw [P.lost_volume hh]
  rw [← measureReal_biUnion_finset (P.disjoint_discarded hh)
    (fun i _ => P.measurable_discarded i) (fun i _ => (P.finite_discarded i).ne)]
  have he : core P.x r ⊆ core P.x (r+h) := by
    intro z hz
    exact ⟨hz.1,fun k => (hz.2 k).trans (add_le_add_right
      (le_add_of_nonneg_right hh.le) _)⟩
  have hs : (⋃ i ∈ s, P.discarded i) ⊆ core P.x (r+h) \ core P.x r := by
    intro z hz
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hz
    exact ⟨extended (P.inside i hi) hy.1,hy.2⟩
  refine (measureReal_mono hs (measure_ne_top_of_subset sdiff_subset
    (core_finite _ _).ne)).trans_eq ?_
  rw [measureReal_sdiff he measurableSet_Icc (core_finite _ _).ne,
    core_volume _ (add_nonneg hr hh.le), core_volume _ hr]

lemma interior (hh : 0 < h) : core (shift P.x h) (r-h) ⊆ P.region := by
  intro y hy
  obtain ⟨z,hz⟩ := site_exists P.θ hh y
  obtain ⟨i,hi,rfl⟩ := P.complete z (contracted hy hz)
  refine mem_iUnion₂.mpr ⟨i,hi,hz,?_,?_⟩
  · intro k
    exact (le_add_of_nonneg_right hh.le).trans (hy.1 k)
  · intro k
    have hu := hy.2 k
    unfold shift at *
    linarith

lemma uncovered (hh : 0 < h) (hr : h ≤ r) :
    volume.real (core P.x r \ P.region) ≤ r^d - (r-h)^d := by
  rw [measureReal_sdiff P.region_subset P.region_measurable (core_finite _ _).ne,
    core_volume _ (hh.le.trans hr), ← core_volume (shift P.x h) (sub_nonneg.mpr hr)]
  exact sub_le_sub_left (measureReal_mono (P.interior hh)
    (measure_ne_top_of_subset P.region_subset (core_finite _ _).ne)) _

end Patch
end BerryTabor.Rare.Box
