module

public import BerryTabor.PhaseBridgeRatio
public import BerryTabor.PhaseBridgePrimitive
public import BerryTabor.CanonicalDeck

@[expose] public section


/-! # Recenter independent patches at any point in their common image -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {q p : V × V → V} {s t : ℝ} {a b u v : V × V}
    (G : Patch q p a t) (H : Patch q p b s)

/-- The originally constructed pointwise inverse remains a left inverse
on a neighborhood of *each* point of the mixed-coordinate patch. -/
theorem inverse_germ (hu : u ∈ G.D) :
    ∀ᶠ x in 𝓝 (G.z u), G.z (project q p t x) = x := by
  have h := (G.good u hu).1
  let L := (jac q p t (G.z u)).toLinearMap
  have hi : Function.Injective L := mixed_injective h
  let T := (LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (project q p t) T.toContinuousLinearMap (G.z u) := h.2.1.derivative t
  have hc : ContDiffAt ℝ ∞ (project q p t) (G.z u) :=
    (h.2.1.1.add (h.2.1.2.1.const_smul t)).prodMk contDiffAt_snd
  let e := hc.toOpenPartialHomeomorph (project q p t) hd (by simp)
  have he : G.z u ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hp := hd.continuousAt.tendsto
  rw [h.2.2.1] at hp
  have hz := h.1.continuousAt.tendsto.comp hp
  filter_upwards [e.open_source.mem_nhds he,hz.eventually (e.open_source.mem_nhds he),
    hp.eventually (G.opened.mem_nhds hu)] with x hx hy hw
  exact e.injOn hy hx (G.good _ hw).1.2.2.1

def recenter (hu : u ∈ G.D) : Generator q p (G.z u) t where
  pos := G.pos
  z := G.z
  S := G.S
  source := inverse_germ G hu
  target := by
    rw [(G.good u hu).1.2.2.1]
    exact (G.opened.eventually_mem hu).mono (fun y hy => G.good y hy)

def recenterAt {x : V × V} (hu : u ∈ G.D) (hx : G.z u = x) : Generator q p x t where
  pos := G.pos
  z := G.z
  S := G.S
  source := by rw [← hx]; exact inverse_germ G hu
  target := by rw [← hx]; exact (recenter G hu).target

theorem aligned_action {x : V × V} (hu : u ∈ G.D) (hx : G.z u = x)
    {F : V × V → ℝ} (hf : Deck.Aligned G F) :
    action (recenterAt G hu hx) x = F x + ⟪x.1,x.2⟫ := by
  change G.S (project q p t x) - t/2 * ⟪p x,p x⟫ = _
  rw [← hx,(G.good u hu).1.2.2.1,hf u hu,Deck.lifted,add_sub_cancel_right]

theorem aligned_overlap {x : V × V} (hu : u ∈ G.D) (hv : v ∈ H.D)
    (hx : G.z u = x) (hy : H.z v = x)
    {F : V × V → ℝ} (hf : Deck.Aligned G F) (hg : Deck.Aligned H F) :
    SamePrimitive (recenterAt G hu hx) (recenterAt H hv hy) := by
  rw [primitive_iff,aligned_action G hu hx hf,aligned_action H hv hy hg]

end BerryTabor.Canonical.PhaseBridge
