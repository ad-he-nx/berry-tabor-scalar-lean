module

public import BerryTabor.RephaseInserted
public import BerryTabor.DivisionWindows

@[expose] public section


/-! # Compact projection of the active part of the critical graph -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Unity
open scoped ContDiff
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive} {L R : Site c S}
    {x : E d × E d}

def footprint (L : Site c S) (a : L.W.Column) :=
  {x | x ∈ L.chart.piece.source ∧ L.location x ∈ tsupport a.a}

def shadow (L : Site c S) (a : L.W.Column) := down '' footprint L a

theorem footprint_compact (L : Site c S) (a : L.W.Column) : IsCompact (footprint L a) := by
  let f (u : Input d) := L.G.z u.2.2
  have hc : ContinuousOn f (tsupport a.a) := by
    intro u hu
    have hi := L.W.enlarge.inside u (a.inside hu)
    exact ((L.G.good _ hi).1.1.continuousAt.comp (f := fun u : Input d => u.2.2)
      (continuous_snd.snd.continuousAt (x := u))).continuousWithinAt
  have hk := a.compact.image_of_continuousOn hc
  have hs : f '' tsupport a.a ⊆ L.chart.piece.source := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,L.W.enlarge.inside u (a.inside hu),rfl⟩
  have hd : ContinuousOn L.location (f '' tsupport a.a) :=
    fun _ hu => (L.location_continuous (hs hu)).continuousWithinAt
  have he : footprint L a = (f '' tsupport a.a) ∩ L.location ⁻¹' tsupport a.a := by
    ext x
    exact ⟨fun h => ⟨⟨L.location x,h.2,(L.inverse h.1).2⟩,h.2⟩,fun h => ⟨hs h.1,h.2⟩⟩
  rw [he]
  exact hk.of_isClosed_subset (hd.preimage_isClosed_of_isClosed hk.isClosed (isClosed_tsupport _)) inter_subset_left

theorem shadow_compact (L : Site c S) (a : L.W.Column) : IsCompact (shadow L a) :=
  (footprint_compact L a).image down_continuous

theorem shadow_inside (L : Site c S) (a : L.W.Column) :
    shadow L a ⊆ univ ×ˢ D := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨mem_univ _,(L.inside hx.1).2⟩

theorem shadow_active {a : L.W.Column} {g : Angular.Angle d × E d → ℂ}
    (ha : L.Profile a g) (hx : x ∈ univ ×ˢ D) (hne : g (down x) ≠ 0) :
    down x ∈ shadow L a := by
  obtain ⟨k,hk⟩ := ha.active _ hx hne
  let y := x + (latticeMap d k,0)
  have he : down y = down x := (down_eq hx (L.inside hk)).mpr ⟨k,rfl⟩
  have hn : a.a (L.location y) ≠ 0 := by
    change a.a (0,L.q y,L.proj y) ≠ 0
    rw [ha.graph y hk,he]
    exact mul_ne_zero (factor_ne hk) hne
  exact ⟨y,⟨hk,subset_closure hn⟩,he⟩

theorem shadow_source {a : L.W.Column} (hx : x ∈ univ ×ˢ D) (h : down x ∈ shadow L a) :
    ∃ k : Rare.Box.Label d, x + (latticeMap d k,0) ∈ footprint L a := by
  obtain ⟨y,hy,he⟩ := h
  obtain ⟨k,rfl⟩ := (down_eq hx (L.inside hy.1)).mp he
  exact ⟨k,hy⟩

end BerryTabor.Canonical.Transport.Rephase
