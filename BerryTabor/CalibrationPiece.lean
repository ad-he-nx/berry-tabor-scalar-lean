module

public import BerryTabor.CalibrationPrimitive
public import BerryTabor.CalibrationGeometric
public import BerryTabor.ChangeDensitySmooth

@[expose] public section


/-!
# Patches with a common primitive, constant phase and smooth half-density

Every sufficiently small positive shear gives a regular patch at the
chosen point. The normalization is independent of every later overlap.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations
open Set Filter Topology Stationary Maslov Maslov.Geometry Transport Transport.Inertia
open scoped ContDiff

variable {d : ℕ} {D : Set (E d)} {J : Type*} {C : Configurations D J}

structure Piece (c : C.Choice) (R : C.Primitive) (i : J) (a : Cover D) (t : ℝ) where
  patch : Patch (C.q i) (C.p i) a.val t
  aligned : Deck.Aligned patch R.S
  inside : ∀ u ∈ patch.D, ∃ x : Cover D, patch.z u = x.val ∧ projectBase x ∈ C.U i
  fourth : c.weight i t a ^ 4 = 1
  constant : ∀ u ∈ patch.D, ∀ x : Cover D, patch.z u = x.val → c.weight i t x = c.weight i t a
  half : E d × E d → ℝ
  smooth : ContDiff ℝ ∞ half
  normalization : ∀ u ∈ patch.D, half u = halfFactor (C.q i) (C.p i) t (patch.z u)

variable (c : C.Choice) (R : C.Primitive) {i : J} {a : Cover D}

theorem pieces (hi : projectBase a ∈ C.U i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Nonempty (Piece c R i a t) := by
  filter_upwards [R.aligned hi] with t ht
  obtain ⟨G,hG⟩ := ht
  obtain ⟨V,hV,hphase⟩ := (mem_nhds_subtype _ a _).mp (c.constant hi G.toGenerator)
  have hz := G.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [G.source.self_of_nhds] at hz
  have hd : ∀ᶠ u in 𝓝 (project (C.q i) (C.p i) t a.val),
      ContDiffAt ℝ ∞ (halfFactor (C.q i) (C.p i) t ∘ G.z) u := by
    filter_upwards [G.target,hz.eventually (recenter_near G.toGenerator)] with u hu hv
    exact (halfFactor_smooth hv.choose).comp u hu.1.1
  obtain ⟨b,hb,hb'⟩ := smooth_extension hd
  have hh := ((G.opened.eventually_mem G.center).and hb').and
    (hz.eventually ((C.domain_near hi).and (show ∀ᶠ y in 𝓝 a.val, y ∈ V from hV)))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hh
  let L : Patch (C.q i) (C.p i) a.val t :=
    ⟨G.toGenerator,G.smooth,U,ho,hu,fun _ hy => G.good _ (hU hy).1.1⟩
  refine ⟨⟨L,fun _ hy => hG _ (hU hy).1.1,?_,c.fourth hi G.toGenerator,?_,b,hb,
    fun _ hy => (hU hy).1.2⟩⟩
  · intro u hu
    obtain ⟨hx,hx'⟩ := (hU hu).2.1
    exact ⟨⟨_,hx⟩,rfl,hx'⟩
  · intro u hu x he
    have hv : x.val ∈ V := by rw [← he]; exact (hU hu).2.2
    exact hphase (show x ∈ Subtype.val ⁻¹' V from hv)

namespace Piece

variable {c R} {t : ℝ} (L : Piece c R i a t)

def unit (_L : Piece c R i a t) := c.weight i t a

def source := L.patch.z '' L.patch.D

theorem mem_source : a.val ∈ L.source :=
  ⟨_,L.patch.center,L.patch.toGenerator.source.self_of_nhds⟩

theorem source_open : IsOpen L.source := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u,hu,rfl⟩
  have hp := ((L.patch.good u hu).1.2.1.derivative t).continuousAt.tendsto
  rw [(L.patch.good u hu).1.2.2.1] at hp
  filter_upwards [hp.eventually (L.patch.opened.eventually_mem hu),
    PhaseBridge.inverse_germ L.patch hu] with y hy he
  exact ⟨_,hy,he⟩

theorem domain {x : Cover D} (hx : x.val ∈ L.source) : projectBase x ∈ C.U i := by
  obtain ⟨u,hu,h⟩ := hx
  obtain ⟨y,hy,h'⟩ := L.inside u hu
  rwa [show x = y from Subtype.ext (h.symm.trans hy)]

theorem phase_eq {x : Cover D} (hx : x.val ∈ L.source) : c.weight i t x = L.unit := by
  obtain ⟨u,hu,h⟩ := hx
  exact L.constant u hu x h

end Piece
end BerryTabor.Canonical.Calibration.Configurations
