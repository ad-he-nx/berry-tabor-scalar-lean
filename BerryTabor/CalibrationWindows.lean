module

public import BerryTabor.CalibrationBase

@[expose] public section


/-!
# Automatic refinement by all regular positive shears

An original chart window need not admit a common shear. The refined
cover indexes the chart together with the shear. The generator on
one angle lift transports to any other lift of the same torus point.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations
open Set Filter Topology Stationary Maslov Maslov.Geometry Transport Transport.Inertia
open Rare.Box (Label)

variable {d : ℕ} {D : Set (E d)} {J : Type*} (C : Configurations D J)
    {i : J} {x : Cover D} {t : ℝ}

theorem domain_near (hi : projectBase x ∈ C.U i) :
    ∀ᶠ y in 𝓝 x.val, ∃ hy : y ∈ univ ×ˢ D, projectBase ⟨y,hy⟩ ∈ C.U i := by
  have he := (isOpen_univ.prod C.opened).isOpenMap_subtype_val _
    ((C.domain i).preimage projectBase_continuous)
  filter_upwards [he.eventually_mem (show x.val ∈ _ from ⟨x,hi,rfl⟩)] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨z.property,hz⟩

theorem canonical_near (hi : projectBase x ∈ C.U i) :
    ∀ᶠ y in 𝓝 x.val, CanonicalAt (C.q i) (C.p i) y := by
  filter_upwards [C.domain_near hi] with y hy
  obtain ⟨h,h'⟩ := hy
  exact C.canonical i ⟨y,h⟩ h'

theorem lifted_match (hi : projectBase x ∈ C.U i) (k : Label d) :
    PhaseBridge.Match (C.q i) (C.p i) (C.q i) (C.p i) x.val (latticeMap d k) := by
  constructor
  · filter_upwards [C.domain_near hi] with y hy
    obtain ⟨h,h'⟩ := hy
    exact (C.periodic i k ⟨y,h⟩ h').1.symm
  · filter_upwards [C.domain_near hi] with y hy
    obtain ⟨h,h'⟩ := hy
    exact (C.periodic i k ⟨y,h⟩ h').2.symm

def regular (j : J × ℝ) : Set (Cover D) :=
  {x | projectBase x ∈ C.U j.1 ∧ Nonempty (Generator (C.q j.1) (C.p j.1) x.val j.2)}

def window (j : J × ℝ) : Set (Base D) := projectBase '' C.regular j

theorem regular_open (j : J × ℝ) : IsOpen (C.regular j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,⟨G⟩⟩
  filter_upwards [projectBase_continuous.continuousAt.eventually ((C.domain _).eventually_mem hx),
    continuous_subtype_val.continuousAt.eventually (recenter_near G)] with y hy hg
  exact ⟨hy,⟨hg.choose⟩⟩

theorem window_open (j : J × ℝ) : IsOpen (C.window j) :=
  projectBase_open C.opened _ (C.regular_open j)

theorem mem_window {j : J × ℝ} :
    projectBase x ∈ C.window j ↔ x ∈ C.regular j := by
  refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y,⟨hi,⟨G⟩⟩,he⟩
  have hi' : projectBase x ∈ C.U j.1 := he ▸ hi
  obtain ⟨k,rfl⟩ := projectBase_fiber he
  exact ⟨hi',⟨PhaseBridge.liftGenerator G (C.lifted_match hi' k) 0⟩⟩

theorem window_cover (y : Base D) : ∃ j, y ∈ C.window j := by
  obtain ⟨x,rfl⟩ := projectBase_surjective y
  obtain ⟨i,hi⟩ := C.covers (projectBase x)
  obtain ⟨t,hg⟩ := (generators (C.canonical_near hi)).exists
  exact ⟨(i,t),C.mem_window.mpr ⟨hi,hg⟩⟩

end BerryTabor.Canonical.Calibration.Configurations
