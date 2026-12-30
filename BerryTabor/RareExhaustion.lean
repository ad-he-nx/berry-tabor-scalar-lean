module

public import BerryTabor.MatchingFrame
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section


/-!
# Countable families of oriented cubes exhaust the regular action region

First fill the region by the half-open cells of a common rational grid,
keeping only cells whose closed hull has a fixed derivative sign. Next
truncate to finitely many cells and shorten all sides by the same rational
amount. This gives genuine disjointness, even at the boundary, without any
regularity assumption on the boundary of the open region.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace BerryTabor.Batch
open Rare.Box (Point core Label tile site)

variable {d : ℕ}

def Frame.rational (F : Frame d) : Prop := ∀ j, ∃ q : ℚ, F.lo j = q

abbrev RationalFrame (d : ℕ) := {F : Frame d // F.rational}

instance (d : ℕ) : Countable (RationalFrame d) := by
  let f : (Fin d → ℚ) × Bool → Frame d := fun z => ⟨fun j => (z.1 j : ℝ), z.2⟩
  have hc : {F : Frame d | F.rational}.Countable := by
    refine (countable_range f).mono ?_
    rintro ⟨x,b⟩ hx
    change ∀ j, ∃ q : ℚ, x j = q at hx
    choose q hq using hx
    exact ⟨(q,b), congrArg (fun y => Frame.mk y b) (funext hq).symm⟩
  exact hc.to_subtype

namespace Exhaustion

def step (n : ℕ) : ℚ := 1 / (n + 1)

lemma step_pos (n : ℕ) : 0 < (step n : ℝ) := by
  unfold step
  positivity

lemma step_limit : Tendsto (fun n => (step n : ℝ)) atTop (𝓝 0) := by
  simpa only [step, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

variable (O : Set (Point d)) (g : Point d → ℝ)

def region (b : Bool) : Set (Point d) := {x | x ∈ O ∧ if b then g x < 0 else 0 < g x}

lemma open_region (hO : IsOpen O) (hg : Continuous g) (b : Bool) :
    IsOpen (region O g b) := by
  cases b
  · exact hO.inter (isOpen_lt continuous_const hg)
  · exact hO.inter (isOpen_lt hg continuous_const)

def good (h : ℝ) (i : Label d) : Prop :=
  ∃ b, core (site 0 h i) h ⊆ region O g b

def tiles (h : ℝ) : Set (Point d) :=
  ⋃ i, ⋃ _ : good O g h i, tile (site 0 h i) h

lemma tiles_measurable (h : ℝ) : MeasurableSet (tiles O g h) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => Rare.Box.tile_measurable _ _

lemma same_core {h : ℝ} (hh : 0 ≤ h) {z x y : Point d} (hx : x ∈ core z h) (hy : y ∈ core z h) :
    dist y x ≤ h := by
  refine (dist_pi_le_iff hh).mpr fun j => ?_
  have h₁ := hx.2 j
  have h₂ := hy.2 j
  unfold Rare.Box.shift at h₁ h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith only [h₁, h₂, hx.1 j, hy.1 j]

lemma in_tiles (hO : IsOpen O) (hg : Continuous g) {x : Point d}
    (hx : x ∈ O) (hne : g x ≠ 0) : ∀ᶠ n in atTop, x ∈ tiles O g (step n) := by
  have he : ∃ b, x ∈ region O g b := by
    rcases lt_or_gt_of_ne hne with hn|hn
    · exact ⟨true,hx,hn⟩
    · exact ⟨false,hx,hn⟩
  obtain ⟨b,hb⟩ := he
  obtain ⟨δ,hδ,hi⟩ := Metric.isOpen_iff.mp (open_region O g hO hg b) x hb
  filter_upwards [step_limit.eventually (gt_mem_nhds hδ)] with n hn
  obtain ⟨i,hi'⟩ := Rare.Box.site_exists 0 (step_pos n) x
  refine mem_iUnion₂.mpr ⟨i, ⟨b, ?_⟩, hi'⟩
  intro y hy
  exact hi (Metric.mem_ball.mpr ((same_core (step_pos n).le
    (Rare.Box.tile_subset_core _ _ hi') hy).trans_lt hn))

lemma miss_limit {T : Set (Point d)} {S : ℕ → Set (Point d)}
    (hO : MeasurableSet O) (hV : volume O ≠ ∞)
    (hT : MeasurableSet T) (hS : ∀ n, MeasurableSet (S n))
    (hae : ∀ᵐ x ∂volume.restrict O, ∀ᶠ n in atTop, x ∈ S n ↔ x ∈ T) :
    Tendsto (fun n => volume.real (O \ S n)) atTop (𝓝 (volume.real (O \ T))) := by
  have hf : volume (O \ T) ≠ ∞ := ne_top_of_le_ne_top hV (measure_mono sdiff_subset)
  refine (ENNReal.tendsto_toReal hf).comp
    (tendsto_measure_of_ae_tendsto_indicator (As := fun n => O \ S n) atTop
      (hO.diff hT) (fun n => hO.diff (hS n)) hO hV (.of_forall fun _ => sdiff_subset) ?_)
  filter_upwards [(ae_restrict_iff' hO).mp hae] with x hx
  by_cases hx' : x ∈ O
  · filter_upwards [hx hx'] with n hn
    simp only [Set.mem_sdiff, hn]
  · exact .of_forall fun n => by simp [hx']

lemma tile_limit (hO : IsOpen O) (hV : volume O ≠ ∞) (hg : Continuous g)
    (hne : ∀ᵐ x ∂volume.restrict O, g x ≠ 0) :
    Tendsto (fun n => volume.real (O \ tiles O g (step n))) atTop (𝓝 0) := by
  have hh : volume.real (O \ univ) = 0 := by simp
  rw [← hh]
  apply miss_limit O hO.measurableSet hV MeasurableSet.univ (fun _ => tiles_measurable O g _)
  filter_upwards [ae_restrict_mem hO.measurableSet, hne] with x hx hx'
  filter_upwards [in_tiles O g hO hg hx hx'] with n hn
  simp [hn]

variable (h : ℝ)

open scoped Classical
def labels (n : ℕ) : Finset (Label d) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n:ℤ)) (n:ℤ))).filter (good O g h)

lemma label_good {n : ℕ} {i : Label d} (hi : i ∈ labels O g h n) : good O g h i :=
  (Finset.mem_filter.mp hi).2

lemma label_eventually {i : Label d} (hi : good O g h i) :
    ∀ᶠ n in atTop, i ∈ labels O g h n := by
  have hs : ∀ᶠ n in atTop, ∀ k, (i k).natAbs ≤ n :=
    eventually_all.mpr fun k => eventually_ge_atTop _
  filter_upwards [hs] with n hn
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_, hi⟩
  have := hn k
  omega

def inset (n : ℕ) (i : Label d) := core (site 0 h i) (h - (step n : ℝ))

lemma inset_subset (n : ℕ) (i : Label d) : inset h n i ⊆ tile (site 0 h i) h := by
  intro x hx j _
  refine ⟨hx.1 j, (hx.2 j).trans_lt ?_⟩
  exact add_lt_add_right (sub_lt_self _ (step_pos n)) _

lemma inset_eventually {i : Label d} {x : Point d} (hx : x ∈ tile (site 0 h i) h) :
    ∀ᶠ n in atTop, x ∈ inset h n i := by
  have hs : ∀ᶠ n in atTop, ∀ k, (step n : ℝ) < site 0 h i k + h - x k :=
    eventually_all.mpr fun k =>
      step_limit.eventually (gt_mem_nhds (sub_pos.mpr (hx k (mem_univ _)).2))
  filter_upwards [hs] with n hn
  refine ⟨fun k => (hx k (mem_univ _)).1, fun k => ?_⟩
  unfold Rare.Box.shift
  linarith only [hn k]

def union (n : ℕ) : Set (Point d) := ⋃ i ∈ labels O g h n, inset h n i

lemma union_measurable (n : ℕ) : MeasurableSet (union O g h n) :=
  Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc)

lemma union_limit (hO : IsOpen O) (hV : volume O ≠ ∞) :
    Tendsto (fun n => volume.real (O \ union O g h n)) atTop
      (𝓝 (volume.real (O \ tiles O g h))) := by
  apply miss_limit O hO.measurableSet hV (tiles_measurable O g h) (union_measurable O g h)
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ tiles O g h
  · obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
    filter_upwards [label_eventually O g h hi, inset_eventually h hx'] with n hn hxn
    exact iff_of_true (mem_iUnion₂.mpr ⟨i,hn,hxn⟩) hx
  · refine Eventually.of_forall fun n => iff_of_false ?_ hx
    intro hy
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hy
    exact hx <| mem_iUnion₂.mpr ⟨i,label_good O g h hi,inset_subset h n i hx'⟩

end Exhaustion

open Exhaustion

/-- Finite rational frames in the two sign regions, with any prescribed loss
in Lebesgue volume. The sign function may be the first partial derivative.
Only finite volume, and no condition on the boundary of O, is used. -/
theorem exhaust {O : Set (Point d)} {g : Point d → ℝ}
    (hO : IsOpen O) (hV : volume O ≠ ∞) (hg : Continuous g)
    (hne : ∀ᵐ x ∂volume.restrict O, g x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (L : ℚ) (F : Fin m → Frame d), 0 < L ∧
      (∀ i j, ∃ q : ℚ, (F i).lo j = q) ∧
      (∀ i, core (F i).lo L ⊆ O) ∧
      Pairwise (fun i j => Disjoint (core (F i).lo L) (core (F j).lo L)) ∧
      (∀ i, ∀ x ∈ core (F i).lo L, if (F i).rev then g x < 0 else 0 < g x) ∧
      volume.real (O \ ⋃ i, core (F i).lo L) < ε := by
  obtain ⟨l,hl⟩ := ((tile_limit O g hO hV hg hne).eventually (gt_mem_nhds hε)).exists
  let h := (step l : ℝ)
  obtain ⟨n,hn,hs⟩ := (((union_limit O g h hO hV).eventually (gt_mem_nhds hl)).and
    (step_limit.eventually (gt_mem_nhds (step_pos l)))).exists
  let s := labels O g h n
  let m := Fintype.card ↥s
  let e : Fin m ≃ ↥s := (Fintype.equivFin ↥s).symm
  have he (i : Fin m) : ∃ b, core (site 0 h (e i).val) h ⊆ region O g b :=
    label_good O g h (e i).property
  choose b hb using he
  let F : Fin m → Frame d := fun i => ⟨site 0 h (e i).val, b i⟩
  let L : ℚ := step l - step n
  have hL : (L : ℝ) = h - (step n : ℝ) := Rat.cast_sub _ _
  have sub (i : Fin m) : core (F i).lo L ⊆ tile (site 0 h (e i).val) h := by
    rw [hL]
    exact inset_subset h n _
  have goodF (i : Fin m) : core (F i).lo L ⊆ region O g (b i) :=
    (sub i).trans ((Rare.Box.tile_subset_core _ _).trans (hb i))
  refine ⟨m,L,F,?_,?_,fun i _ hx => (goodF i hx).1,?_,fun i _ hx => (goodF i hx).2,?_⟩
  · rw [← Rat.cast_pos (K := ℝ), hL]
    exact sub_pos.mpr hs
  · intro i j
    refine ⟨step l * ((e i).val j : ℚ), ?_⟩
    simp only [F,site,Pi.zero_apply, add_zero, Rat.cast_mul,Rat.cast_intCast,h]
  · intro i j hij
    refine disjoint_left.mpr fun _ hi hj => hij (e.injective (Subtype.ext ?_))
    exact Rare.Box.site_unique 0 (step_pos l) (sub i hi) (sub j hj)
  · have hu : (⋃ i, core (F i).lo L) = Exhaustion.union O g h n := by
      rw [hL]
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion₂.mpr ⟨(e i).val,(e i).property,hi⟩
      · intro hx
        obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
        obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
        refine mem_iUnion.mpr ⟨j, ?_⟩
        change x ∈ inset h n (e j).val
        rw [hj]
        exact hx'
    rw [hu]
    exact hn

end BerryTabor.Batch
