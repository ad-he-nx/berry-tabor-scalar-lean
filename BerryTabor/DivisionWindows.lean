module

public import BerryTabor.DivisionFamily

@[expose] public section


/-! # Open extension of the admissible windows of a finite model -/
noncomputable section
namespace BerryTabor.Canonical.Window
open Set Filter Topology MeasureTheory IntegralActions Symbol Toroidal Stationary

variable {d : ℕ} {t : ℝ} {q p : E d × E d → E d} {r : E d × E d}
    {G : Patch q p r t} {W : Window G}

def Room (W : Window G) (a : W.Column) : Prop :=
  ∀ u ∈ tsupport a.a, W.enlarge.U ∈ 𝓝 u

theorem expand_compact (W : Window G) {K : Set (Input d)} (hk : IsCompact K)
    (hu : K ⊆ W.enlarge.U) :
    ∃ V : Window G, ∀ u ∈ K, V.enlarge.U ∈ 𝓝 u := by
  let z := focus q p t r
  let L := insert z K
  have hL : IsCompact L := hk.insert z
  have hi : L ⊆ W.enlarge.U := insert_subset (mem_of_mem_nhds W.enlarge.near) hu
  let M := (joinPair (m := d)) ⁻¹' W.chart.domain
  have hm : IsOpen M := W.chart.domain_open.preimage
    (by unfold joinPair; fun_prop)
  have hc : L ×ˢ L ⊆ M := fun _ h => W.enlarge.common ⟨hi h.1,hi h.2⟩
  obtain ⟨U,V,hU,hV,hu,hv,he⟩ := generalized_tube_lemma hL hL hm hc
  let O := U ∩ V ∩ {u : Input d | u.2.2 ∈ G.D}
  have ho : IsOpen O := (hU.inter hV).inter
    (G.opened.preimage (continuous_snd.comp continuous_snd))
  have hl : L ⊆ O :=
    fun u h => ⟨⟨hu h,hv h⟩,W.enlarge.inside u (hi h)⟩
  let T : Window G := ⟨W.chart,O,ho.mem_nhds (hl (mem_insert z K)),
    fun _ h => h.2,fun _ h => he ⟨h.1.1.1,h.2.1.2⟩⟩
  exact ⟨T,fun u h => mem_of_superset (ho.mem_nhds (hl (mem_insert_of_mem z h)))
    fun v hv => ⟨v.2.1,hv⟩⟩

theorem accommodate (C D : W.Column) :
    ∃ (V : Window G) (C' D' : V.Column), C'.a = C.a ∧ D'.a = D.a ∧ V.Room C' ∧ V.Room D' := by
  obtain ⟨V,hV⟩ := W.expand_compact (C.compact.union D.compact)
    (union_subset C.inside D.inside)
  exact ⟨V,⟨C.a,C.smooth,C.compact,fun u h => mem_of_mem_nhds (hV u (.inl h))⟩,
    ⟨D.a,D.smooth,D.compact,fun u h => mem_of_mem_nhds (hV u (.inr h))⟩,rfl,rfl,
    fun u h => hV u (.inl h),fun u h => hV u (.inr h)⟩

end BerryTabor.Canonical.Window
