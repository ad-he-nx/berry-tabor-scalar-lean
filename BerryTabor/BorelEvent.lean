module

public import BerryTabor.BorelMesh

@[expose] public section


/-! # A Borel sufficient event independent of the background -/
noncomputable section
namespace BerryTabor.Candidates
open MeasureTheory Set Filter Topology

variable {H Ω : Type*} [MeasurableSpace H] [MeasurableSpace Ω] {μ : Measure Ω}
    (D : Candidates H) {d n : ℕ}

def pull (f : Ω → H) : Candidates Ω where
  good k := D.good k ∘ f
  X k := D.X k ∘ f
  r k := D.r k ∘ f

def event (d : ℕ) : Set H :=
  {u | ∀ k (a b : ℚ), a < b → ∀ p : tests,
    D.good k u → MeshLaw d (D.X k u) (D.r k u) p.val a b}

structure Observable (d : ℕ) : Prop where
  good : ∀ k, MeasurableSet {u | D.good k u}
  model : ∀ k (a b : ℚ), a < b → ∀ (p : tests) (x : Nodes d),
    Measurable (fun u => ∫ e, physicalTest p.val (D.X k u (node x)) ((node x)^d) e
      ∂uniformBand a b)
  profile : ∀ k (a b : ℚ), a < b → ∀ p : tests,
    Measurable (fun u => ∫ e, (D.r k u).laplace p.val e ∂uniformBand a b)

private lemma hall {I : Sort*} [Countable I] {g : I → H → Prop}
      (hm : ∀ i, MeasurableSet {x | g i x}) : MeasurableSet {x | ∀ i, g i x} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter hm

theorem measurable_event (h : D.Observable d) : MeasurableSet (D.event d) := by
  unfold event
  refine hall fun k => hall fun a => hall fun b => hall fun hab => hall fun p => ?_
  have he : {u | D.good k u → MeshLaw d (D.X k u) (D.r k u) p.val a b} =
      {u | D.good k u}ᶜ ∪ {u | MeshLaw d (D.X k u) (D.r k u) p.val a b} := by
    ext x
    simp [imp_iff_not_or]
  rw [he]
  exact (h.good k).compl.union
    (measurableSet_tendsto_fun (l := nodes d) (h.model k a b hab p) (h.profile k a b hab p))

omit [MeasurableSpace H] in
theorem ae_event {f : Ω → H} (h : (D.pull f).Trials μ d) :
    ∀ᵐ ω ∂μ, f ω ∈ D.event d := by
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
    ae_all_iff.mpr fun hab => ae_all_iff.mpr fun p => ?_
  filter_upwards [(h k a b hab p.val).ae_limit] with ω hh
  exact fun hg => (hh hg).mesh


/-- Only geometric interpolation of the *model* is needed off the mesh. -/
def Interpolates (d : ℕ) (u : H) : Prop :=
  ∀ k, D.good k u → ∃ Y, MeshCoupled d (D.X k u) Y

omit [MeasurableSpace H] in
theorem conclusion {u : H} (he : u ∈ D.event (n+2)) (hi : D.Interpolates (n+2) u)
    {V : PhaseBand} {S : ℝ → SpectralBand} (hG : D.Geometry n u V S) :
    V.Conclusion (n+2) S := by
  have hd : 0 < n+2 := by omega
  have h := hG.absolute
  have hc := V.cumulative h
  have hm : hc.band.mass = V.mass := by
    change V.F V.b - V.F V.a = _
    rw [V.bottom h, V.top, add_sub_cancel_left]
  refine V.conclusion_of_weak h (poisson_of_charts hd hc.physical (hm.symm ▸ hG.weyl) ?_).weak
  intro ε hε
  obtain ⟨k,hk,hcover,G,heq,hN⟩ := hG.charts ε hε
  obtain ⟨Y,hy⟩ := hi k hk
  have hb : BoundedMass (n+2) (D.X k u) := heq.symm ▸ G.count.bounded
  have hr := rational_of_mesh (r := D.r k u) hb hy (fun a b hab p => he k a b hab p hk)
  refine ⟨_,_,hr,V.dominates h G.contained_volume, hm.symm ▸ hcover,?_⟩
  rw [heq,hm]
  exact G.sites hd hε hN hcover

end BerryTabor.Candidates
