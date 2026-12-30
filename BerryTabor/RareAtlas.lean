module

public import BerryTabor.RareExhaustion

@[expose] public section


/-!
# Simultaneous exhaustion of an atlas by physical rational cubes

Chart labels are retained even when two charts occupy identical coordinate
regions. A downward closed local condition can be imposed on every selected
cube. Both mesh size and the subsequent shrinking are chosen uniformly on
a finite subfamily of the charts.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal Classical

noncomputable section

namespace BerryTabor.Batch
open Rare.Box (Point core Label tile site)
open Exhaustion

variable {d : ℕ}

namespace AtlasExhaustion

variable (O : Set (Point d)) (g : Point d → ℝ) (p : Set (Point d) → Prop)

def accepted (h : ℝ) (i : Label d) : Prop :=
  good O g h i ∧ p (core (site 0 h i) h)

def covered (h : ℝ) : Set (Point d) :=
  ⋃ i, ⋃ _ : accepted O g p h i, tile (site 0 h i) h

lemma covered_measurable (h : ℝ) : MeasurableSet (covered O g p h) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => Rare.Box.tile_measurable _ _

lemma cover_limit (ho : IsOpen O) (hv : volume O ≠ ∞) (hg : Continuous g)
    (hne : ∀ᵐ x ∂volume.restrict O, g x ≠ 0)
    (hm : ∀ A B, A ⊆ B → p B → p A)
    (hl : ∀ᵐ x ∂volume.restrict O, ∃ U ∈ 𝓝 x, p U) :
    Tendsto (fun n => volume.real (O \ covered O g p (step n))) atTop (𝓝 0) := by
  have hh : volume.real (O \ univ) = 0 := by simp
  rw [← hh]
  apply miss_limit O ho.measurableSet hv MeasurableSet.univ
    (fun _ => covered_measurable O g p _)
  filter_upwards [ae_restrict_mem ho.measurableSet,hne,hl] with x hx hn hp
  obtain ⟨U,hu,hp'⟩ := hp
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [in_tiles O g ho hg hx hn, step_limit.eventually (gt_mem_nhds hr)]
    with n hi hs
  obtain ⟨i,hi',ht⟩ := mem_iUnion₂.mp hi
  refine iff_of_true (mem_iUnion₂.mpr ⟨i,⟨hi',hm _ U ?_ hp'⟩,ht⟩) (mem_univ _)
  intro y hy
  exact hU (Metric.mem_ball.mpr ((same_core (step_pos n).le
    (Rare.Box.tile_subset_core _ _ ht) hy).trans_lt hs))

variable (h : ℝ)

def selected (n : ℕ) : Finset (Label d) :=
  (labels O g h n).filter (fun i => p (core (site 0 h i) h))

lemma selected_accepted {n : ℕ} {i : Label d} (hi : i ∈ selected O g p h n) :
    accepted O g p h i :=
  ⟨label_good O g h (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩

def inner (n : ℕ) : Set (Point d) := ⋃ i ∈ selected O g p h n, inset h n i

lemma inner_measurable (n : ℕ) : MeasurableSet (inner O g p h n) :=
  Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc)

lemma inner_limit (ho : IsOpen O) (hv : volume O ≠ ∞) :
    Tendsto (fun n => volume.real (O \ inner O g p h n)) atTop
      (𝓝 (volume.real (O \ covered O g p h))) := by
  apply miss_limit O ho.measurableSet hv (covered_measurable O g p h) (inner_measurable O g p h)
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ covered O g p h
  · obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
    filter_upwards [label_eventually O g h hi.1,inset_eventually h hx'] with n hn hxn
    exact iff_of_true (mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hn,hi.2⟩,hxn⟩) hx
  · refine Eventually.of_forall fun n => iff_of_false ?_ hx
    intro hy
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hy
    exact hx <| mem_iUnion₂.mpr ⟨i,selected_accepted O g p h hi,inset_subset h n i hx'⟩

lemma inner_mass (hh : 0 < h) (hv : volume O ≠ ∞) (n : ℕ) :
    volume.real (O \ inner O g p h n) =
      volume.real O - ∑ i ∈ selected O g p h n, volume.real (inset h n i) := by
  have hs : inner O g p h n ⊆ O := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨b,hb⟩ := (selected_accepted O g p h hi).1
    exact (hb (Rare.Box.tile_subset_core _ _ (inset_subset h n i hx'))).1
  rw [measureReal_sdiff hs (inner_measurable O g p h n) hv]
  congr 1
  refine measureReal_biUnion_finset ?_ (fun _ _ => measurableSet_Icc)
    (fun _ _ => isCompact_Icc.measure_lt_top.ne)
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ hi hj =>
    hij (Rare.Box.site_unique 0 hh (inset_subset h n i hi) (inset_subset h n j hj))

variable {J : Type*} {O : J → Set (Point d)} {g : J → Point d → ℝ}
  {p : J → Set (Point d) → Prop}

lemma select (ho : ∀ j, IsOpen (O j)) (hv : (∑' j, volume (O j)) ≠ ∞)
    (hg : ∀ j, Continuous (g j))
    (hne : ∀ j, ∀ᵐ x ∂volume.restrict (O j), g j x ≠ 0)
    (hm : ∀ j, ∀ A B, A ⊆ B → p j B → p j A)
    (hl : ∀ j, ∀ᵐ x ∂volume.restrict (O j), ∃ U ∈ 𝓝 x, p j U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset J) (l n : ℕ), (step n : ℝ) < step l ∧
      (∑' j, volume (O j)).toReal - (∑ j ∈ s,
        ∑ i ∈ selected (O j) (g j) (p j) (step l) n, volume.real (inset (step l) n i)) < ε := by
  have hf := ENNReal.ne_top_of_tsum_ne_top hv
  have ht : Tendsto (fun s : Finset J => ∑ j ∈ s, volume.real (O j)) atTop
      (𝓝 (∑' j, volume (O j)).toReal) := by
    rw [ENNReal.tsum_toReal_eq hf]
    exact ENNReal.hasSum_toReal hv
  obtain ⟨s,hs⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).exists
  have h₁ : Tendsto (fun l => ∑ j ∈ s, volume.real (O j \ covered (O j) (g j) (p j) (step l)))
      atTop (𝓝 (∑ _j ∈ s, (0:ℝ))) :=
    tendsto_finsetSum s fun j _ => cover_limit _ _ _ (ho j) (hf j) (hg j) (hne j) (hm j) (hl j)
  rw [Finset.sum_const_zero] at h₁
  obtain ⟨l,h₁'⟩ := (h₁.eventually (gt_mem_nhds (half_pos hε))).exists
  have h₂ : Tendsto (fun n => ∑ j ∈ s, volume.real (O j \ inner (O j) (g j) (p j) (step l) n))
      atTop (𝓝 (∑ j ∈ s, volume.real (O j \ covered (O j) (g j) (p j) (step l)))) :=
    tendsto_finsetSum s fun j _ => inner_limit _ _ _ _ (ho j) (hf j)
  obtain ⟨n,hn,hs'⟩ := ((h₂.eventually (gt_mem_nhds h₁')).and
    (step_limit.eventually (gt_mem_nhds (step_pos l)))).exists
  refine ⟨s,l,n,hs',?_⟩
  have he (j : J) := inner_mass (O j) (g j) (p j) _ (step_pos l) (hf j) n
  simp only [he, Finset.sum_sub_distrib] at hn
  change (∑' j, volume (O j)).toReal - ε/2 < ∑ j ∈ s, volume.real (O j) at hs
  linarith only [hn,hs]

end AtlasExhaustion

/-- The selected frames are disjoint within each chart. Their volumes add
across the chart labels. Countability is not needed for this finite selection. -/
theorem exhaust_atlas {J : Type*} {O : J → Set (Point d)} {g : J → Point d → ℝ}
    {good : J → Set (Point d) → Prop}
    (ho : ∀ j, IsOpen (O j)) (hv : (∑' j, volume (O j)) ≠ ∞)
    (hg : ∀ j, Continuous (g j))
    (hne : ∀ j, ∀ᵐ x ∂volume.restrict (O j), g j x ≠ 0)
    (hm : ∀ j, ∀ A B, A ⊆ B → good j B → good j A)
    (hl : ∀ j, ∀ᵐ x ∂volume.restrict (O j), ∃ U ∈ 𝓝 x, good j U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (L : ℚ) (κ : Fin m → J) (F : Fin m → Frame d), 0 < L ∧
      (∀ i, (F i).rational) ∧ (∀ i, core (F i).lo L ⊆ O (κ i)) ∧
      Pairwise (fun i j => κ i = κ j → Disjoint (core (F i).lo L) (core (F j).lo L)) ∧
      (∀ i, ∀ x ∈ core (F i).lo L, if (F i).rev then g (κ i) x < 0 else 0 < g (κ i) x) ∧
      (∀ i, good (κ i) (core (F i).lo L)) ∧
      (∑' j, volume (O j)).toReal - ∑ i, volume.real (core (F i).lo L) < ε := by
  obtain ⟨s,l,n,hs,hn⟩ := AtlasExhaustion.select ho hv hg hne hm hl hε
  let h := (step l : ℝ)
  let t (j : J) := AtlasExhaustion.selected (O j) (g j) (good j) h n
  let T : Finset (Σ _ : J, Label d) := s.sigma t
  let m := Fintype.card ↥T
  let e : Fin m ≃ ↥T := (Fintype.equivFin ↥T).symm
  let κ (i : Fin m) := (e i).val.1
  let k (i : Fin m) := (e i).val.2
  have he (i : Fin m) := AtlasExhaustion.selected_accepted (O (κ i)) (g (κ i))
    (good (κ i)) h (n := n) (i := k i) (Finset.mem_sigma.mp (e i).property).2
  choose b hb using fun i => (he i).1
  let F : Fin m → Frame d := fun i => ⟨site 0 h (k i),b i⟩
  let L : ℚ := step l - step n
  have hL : (L : ℝ) = h - (step n : ℝ) := Rat.cast_sub _ _
  have sub (i : Fin m) : core (F i).lo L ⊆ tile (site 0 h (k i)) h := by
    rw [hL]
    exact inset_subset h n _
  have sub' (i : Fin m) := (sub i).trans (Rare.Box.tile_subset_core _ _)
  have hg' (i : Fin m) := (sub' i).trans (hb i)
  refine ⟨m,L,κ,F,?_,?_,fun i _ hx => (hg' i hx).1,?_,fun i _ hx => (hg' i hx).2,
    fun i => hm _ _ _ (sub' i) (he i).2,?_⟩
  · rw [← Rat.cast_pos (K := ℝ),hL]
    exact sub_pos.mpr hs
  · intro i j
    refine ⟨step l * ((k i j) : ℚ),?_⟩
    simp only [F,site,Pi.zero_apply, add_zero, Rat.cast_mul,Rat.cast_intCast,h]
  · intro i j hij hij'
    refine disjoint_left.mpr fun _ hi hj => hij (e.injective (Subtype.ext ?_))
    exact Sigma.ext hij' (heq_of_eq (Rare.Box.site_unique 0 (step_pos l) (sub i hi) (sub j hj)))
  · let f (z : Σ _ : J, Label d) := volume.real (inset h n z.2)
    have heq : ∑ i, volume.real (core (F i).lo L) = ∑ z ∈ T, f z := by
      rw [← Finset.sum_attach T f]
      refine Fintype.sum_equiv e _ (fun z => f z.val) (fun i => ?_)
      rw [hL]
      rfl
    rw [heq,Finset.sum_sigma]
    exact hn

end BerryTabor.Batch
