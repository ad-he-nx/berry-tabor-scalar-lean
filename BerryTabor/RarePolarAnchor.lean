module

public import BerryTabor.RarePolarLaw

@[expose] public section


/-!
# Disjoint collars for action charts without a phase topology

Chartwise closedness of compact tubes and the local section of the
foliation suffice. A point of the action chart avoids the other tube
precisely when its section does, by saturation and invariance.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Foliation
open IntegralActions
open Toroidal.RapidModes (TestCut smooth_smaller)

variable {b d : ℕ} {ι : Type*} {X : Type} [MeasurableSpace X]
    {W : Set X} {μ : Measure X} (A : Foliation μ W ι b d)
    {i j : ι} {S D E : Set (Space d)}

theorem tube_avoid (a : TestCut D) (ho : IsOpen D) (hi : D ⊆ coord d ⁻¹' A.O i)
    (hs : IsCompact S) (hj : S ⊆ coord d ⁻¹' A.O j)
    (hd : Disjoint (A.fullTube i (tsupport a.χ)) (A.fullTube j S)) :
    ∃ c : TestCut D, Polar.Covers c a ∧ Disjoint (A.fullTube i (tsupport c.χ)) (A.fullTube j S) := by
  let F := A.chart (A.index i) ⁻¹' A.fullTube j S
  let V := (A.anchor i ∘ coord d) ⁻¹' Fᶜ
  have hc : IsClosed F := A.closed _ j _ (hs.image (coord d).continuous) (image_subset_iff.mpr hj)
  have hv (x) (hx : x ∈ tsupport a.χ) : V ∈ 𝓝 x := by
    have hu : coord d x ∈ A.O i := hi (a.inside hx)
    have hcont : ContinuousAt (A.anchor i ∘ coord d) x :=
      ((A.smooth i).continuousOn.continuousAt ((A.opened i).mem_nhds hu)).comp
        (coord d).continuous.continuousAt
    refine hcont.preimage_mem_nhds (hc.isOpen_compl.mem_nhds ?_)
    exact disjoint_left.mp hd
      ⟨A.section_mem i hu,x,hx,(A.right_inv i hu).symm⟩
  obtain ⟨χ,hχ,hc',hin,hn⟩ := smooth_smaller a.compact (U := D ∩ V)
    (fun x hx => inter_mem (ho.mem_nhds (a.inside hx)) (hv x hx))
  refine ⟨⟨χ,hχ,hc',hin.trans inter_subset_left⟩,hn,disjoint_left.mpr ?_⟩
  rintro y ⟨hy,x,hx,he⟩ ⟨hj',hz⟩
  have hm := A.fiber i y hy
  rw [← he] at hm
  refine (hin hx).2 ⟨(A.saturated j _ _ hm).mp hj',?_⟩
  rw [mem_preimage,Function.comp_apply,← A.invariant j _ _ hm hj']
  exact hz

theorem tube_enlarge (a : TestCut D) (c : TestCut E)
    (ho : IsOpen D) (ho' : IsOpen E)
    (hi : D ⊆ coord d ⁻¹' A.O i) (hj : E ⊆ coord d ⁻¹' A.O j)
    (hd : Disjoint (A.fullTube i (tsupport a.χ)) (A.fullTube j (tsupport c.χ))) :
    ∃ (a' : TestCut D) (c' : TestCut E), Polar.Covers a' a ∧ Polar.Covers c' c ∧
      Disjoint (A.fullTube i (tsupport a'.χ)) (A.fullTube j (tsupport c'.χ)) := by
  obtain ⟨a',ha,hd⟩ := A.tube_avoid a ho hi c.compact (c.inside.trans hj) hd
  obtain ⟨c',hc,hd⟩ := A.tube_avoid c ho' hj a'.compact (a'.inside.trans hi) hd.symm
  exact ⟨a',c',ha,hc,hd.symm⟩

end BerryTabor.Foliation
