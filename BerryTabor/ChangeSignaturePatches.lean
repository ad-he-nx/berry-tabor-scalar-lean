module

public import BerryTabor.ChangeSignatureAction
public import BerryTabor.MaslovBundle

@[expose] public section


/-!
# Constructing aligned patches in other configuration charts

A single primitive on the angle cover suffices. For each regular
configuration change, the local phase can be fixed on an entire
smaller patch before any other patch is selected.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology Stationary Maslov Maslov.Geometry Set
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Set (E d)} {q p Q P : E d × E d → E d}
    {a : E d × E d} {S : E d × E d → ℝ} {F : E d → E d}
    {C : Geometry D q p} {x : Cover D} {f : C.Branch}

theorem liouville_change (hq : CanonicalAt q p a) (hf : Change q p Q P a F) :
    liouville Q P a = liouville q p a := by
  have he : Q =ᶠ[𝓝 a] F ∘ q := hf.lifted.mono (fun _ h => h.1.symm)
  have hd := ((hf.smooth.differentiable (by simp) (q a)).hasFDerivAt.comp a
    (hq.1.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he
  apply ContinuousLinearMap.ext
  intro v
  rw [liouville_apply,liouville_apply,hd.fderiv,ContinuousLinearMap.comp_apply,
    hf.lifted.self_of_nhds.2]

theorem aligned_near (data : C.Compatible S f) (hf : Change q p Q P x.val F)
    (hQ : ∀ᶠ y in 𝓝 x.val, CanonicalAt Q P y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ G : Patch Q P x.val t, Deck.Aligned G S := by
  apply Deck.aligned_patches hQ
  filter_upwards [(isOpen_univ.prod C.opened).mem_nhds x.property,change_near hf] with y hy hh
  rw [liouville_change (C.canonical ⟨y,hy⟩) hh]
  exact data.primitive y hy

structure LocalPiece (C : Geometry D q p) (S : E d × E d → ℝ) (f : C.Branch)
    (Q P : E d × E d → E d) (x : Cover D) (t : ℝ) where
  patch : Patch Q P x.val t
  aligned : Deck.Aligned patch S
  fourth : chartWeight C f Q P t x ^ 4 = 1
  inside : ∀ u ∈ patch.D, (patch.z u).2 ∈ D
  constant : ∀ u ∈ patch.D, ∀ y : Cover D, patch.z u = y.val →
    chartWeight C f Q P t y = chartWeight C f Q P t x

theorem local_pieces (data : C.Compatible S f) (hf : Change q p Q P x.val F)
    (hQ : ∀ᶠ y in 𝓝 x.val, CanonicalAt Q P y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Nonempty (LocalPiece C S f Q P x t) := by
  filter_upwards [aligned_near data hf hQ] with t ht
  obtain ⟨G,hG⟩ := ht
  obtain ⟨V,hV,hphase⟩ := (mem_nhds_subtype _ x _).mp
    (chartWeight_near C f G.toGenerator hf)
  have hz := G.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [G.source.self_of_nhds] at hz
  have hc := (isOpen_univ.prod C.opened).mem_nhds x.property
  have hh := (G.opened.eventually_mem G.center).and
    (hz.eventually (show ∀ᶠ y in 𝓝 x.val, y ∈ univ ×ˢ D ∩ V from inter_mem hc hV))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hh
  let L : Patch Q P x.val t :=
    ⟨G.toGenerator,G.smooth,U,ho,hu,fun _ hy => G.good _ (hU hy).1⟩
  refine ⟨⟨L,fun _ hy => hG _ (hU hy).1,chartWeight_fourth C f G.toGenerator hf,
    fun _ hy => (hU hy).2.1.2,?_⟩⟩
  intro u hu y he
  have hv : y.val ∈ V := by rw [← he]; exact (hU hu).2.2
  exact hphase (show y ∈ Subtype.val ⁻¹' V from hv)

end BerryTabor.Canonical.Transport.Inertia
