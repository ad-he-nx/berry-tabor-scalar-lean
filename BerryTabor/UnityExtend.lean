module

public import BerryTabor.UnityRack
public import BerryTabor.RareCriticalLocal

@[expose] public section


/-!
# Smooth extensions of physical coordinate transitions

On intersecting patches, a smooth cutoff equals one on a neighborhood
of the entire first patch. On disjoint patches use a point outside the
compact image of the second patch. This prevents artificial coincidences
of positions introduced by extending coordinates off their domains.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

namespace Rack
variable {P : CotangentAtlas m d X I} [Fintype J] (R : Rack P J)


abbrev chart (i : J) := P.chart (R.cover.label i)

theorem member {i : J} {u : M} (h : u ∈ R.cover.U i) :
    u ∈ (R.chart i).e.source := R.cover.inside i (subset_closure h)

abbrev transition (i j : J) := (R.chart i).into (R.chart j)

structure Extension (i j : J) where
  f : E d → E d
  smooth : ContDiff ℝ ∞ f
  identity : i = j → f = id
  agrees : ∀ u ∈ R.cover.U i ∩ R.cover.U j,
    f =ᶠ[𝓝 ((R.chart i).e u)] R.transition i j
  match_eq : ∀ u ∈ R.cover.U i, ∀ v ∈ R.cover.U j,
    f ((R.chart i).e u) = (R.chart j).e v → u = v

variable [CompactSpace M]

theorem compact_image (i : J) :
    IsCompact ((R.chart i).e '' closure (R.cover.U i)) :=
  isClosed_closure.isCompact.image_of_continuousOn
    ((R.chart i).e.continuousOn.mono (R.cover.inside i))

theorem shared {i j : J} (h : (R.cover.U i ∩ R.cover.U j).Nonempty) :
    ∃ f : E d → E d, ContDiff ℝ ∞ f ∧ ∀ u ∈ R.cover.U i,
      f =ᶠ[𝓝 ((R.chart i).e u)] R.transition i j := by
  have ha : (R.chart i).e '' closure (R.cover.U i) ⊆ (R.transition i j).source := by
    rintro _ ⟨u,hu,rfl⟩
    exact (R.chart i).mem_into (R.chart j) (R.cover.inside _ hu) (R.cover.meets i j h hu)
  obtain ⟨χ,hχ,_,hs,h1⟩ := Critical.smooth_mask (R.compact_image i)
    (fun _ hx => (R.transition i j).open_source.mem_nhds (ha hx))
  refine ⟨fun x => χ x • R.transition i j x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiffAt.smul ((R.chart i).into_smooth (R.chart j) (hs hx))
    apply (contDiffAt_const (c := (0 : E d))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    rw [show χ y = 0 from hy,zero_smul]
  · intro u hu
    filter_upwards [h1 _ ⟨u,subset_closure hu,rfl⟩] with y hy
    rw [show χ y = 1 from hy,one_smul]

theorem ext_exists [NeZero d] (i j : J) : Nonempty (R.Extension i j) := by
  by_cases he : i = j
  · subst j
    refine ⟨⟨id,contDiff_id,fun _ => rfl,?_,?_⟩⟩
    · intro u hu
      filter_upwards [(R.chart i).e.open_target.mem_nhds
        ((R.chart i).e.map_source (R.member hu.1))] with x hx
      exact ((R.chart i).e.right_inv hx).symm
    · exact fun _ hu _ hv => (R.chart i).e.injOn (R.member hu) (R.member hv)
  by_cases h : (R.cover.U i ∩ R.cover.U j).Nonempty
  · obtain ⟨f,hf,ha⟩ := R.shared h
    refine ⟨⟨f,hf,fun h => (he h).elim,fun u hu => ha u hu.1,?_⟩⟩
    intro u hu v hv hm
    have hu' := R.cover.meets i j h (subset_closure hu)
    apply (R.chart j).e.injOn hu' (R.member hv)
    exact ((R.chart i).into_from (R.chart j) (R.member hu)).symm.trans
      ((ha u hu).eq_of_nhds.symm.trans hm)
  obtain ⟨p,hp⟩ := Set.nonempty_compl.mpr (R.compact_image j).ne_univ
  refine ⟨⟨fun _ => p,contDiff_const,fun h => (he h).elim,?_,?_⟩⟩
  · exact fun u hu => (h ⟨u,hu⟩).elim
  · exact fun _ _ v hv hm => (hp ⟨v,subset_closure hv,hm.symm⟩).elim

def ext [NeZero d] (i j : J) : R.Extension i j := Classical.choice (R.ext_exists i j)

end Rack
end BerryTabor.Canonical.Unity
