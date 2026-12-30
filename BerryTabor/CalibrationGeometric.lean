module

public import BerryTabor.CalibrationWindows
public import BerryTabor.CalibrationIndependence
public import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section


/-!
# The calibrated atlas of regular shears

The signatures, their locally constant differences and the parity
condition all follow from the nonlinear overlap theorem. No signatures,
partition of unity or deck character are inputs.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations
open Set Filter Topology Stationary Maslov Maslov.Geometry Transport Transport.Inertia Real
open Rare.Box (Label)
open scoped ContDiff

variable {d : ℕ} {D : Set (E d)} {J : Type*} (C : Configurations D J)

def windows : Windows (angleTranslations D (latticeMap d)) (Base D) (J × ℝ) where
  base := projectBase
  continuous := projectBase_continuous
  invariant := projectBase_shift
  U := C.window
  opened := C.window_open
  cover := C.window_cover
  sig i x := projectionIndex (C.q i.1) (C.p i.1) i.2 x.val
  periodic k i x hi := by
    have hm := C.lifted_match (C.mem_window.mp hi).1 k
    have hq := hm.position.fderiv_eq (𝕜 := ℝ)
    have hp := hm.momentum.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right] at hq hp
    simp only [projectionIndex,contact,axisAt,Inertia.axis,angleTranslations,← hq,← hp]
  constant i j x hi hj := by
    obtain ⟨hu,⟨G⟩⟩ := C.mem_window.mp hi
    obtain ⟨hv,⟨H⟩⟩ := C.mem_window.mp hj
    obtain ⟨F,hF⟩ := C.change _ _ x hu hv
    obtain ⟨S,hS,h⟩ := H.extend
    let R : Generator (C.q j.1) (C.p j.1) x.val j.2 := ⟨H.pos,H.z,S,H.source,h⟩
    exact continuous_subtype_val.continuousAt.eventually (index_near G R (Bilinear.split d) hF hS)
  even i j x hi hj := by
    obtain ⟨hu,⟨G⟩⟩ := C.mem_window.mp hi
    obtain ⟨hv,⟨H⟩⟩ := C.mem_window.mp hj
    obtain ⟨F,hF⟩ := C.change _ _ x hu hv
    have he := relative_fourth G H hF
    have he' := Inertia.ratio (q := C.q i.1) (p := C.p i.1) (t := i.2)
      (Q := C.q j.1) (P := C.p j.1) (s := j.2) (a := x.val) 1
    simp only [Inertia.corrected,one_mul] at he'
    rw [he',← Circle.exp_natCast_mul] at he
    convert he using 2
    push_cast
    ring

structure Choice (C : Configurations D J) where
  partition : PartitionOfUnity (J × ℝ) (Base D) univ
  subordinate : partition.IsSubordinate C.window
  lift : Lift (angleTranslations D (latticeMap d)) (C.windows.gauss partition)

theorem calibrate (hc : Convex ℝ D) (hn : D.Nonempty) : Nonempty C.Choice := by
  let : ContractibleSpace (Cover D) :=
    (convex_univ.prod hc).contractibleSpace (univ_nonempty.prod hn)
  let : LocallyPathConnectedSpace (Cover D) :=
    (convex_univ.prod hc).locallyPathConnectedSpace _
  obtain ⟨ρ,hρ⟩ := C.windows.partition
  obtain ⟨f⟩ := C.windows.lift ρ hρ
  exact ⟨⟨ρ,hρ,f⟩⟩

namespace Choice

variable {C} (c : C.Choice) {x : Cover D} {i : J} {t : ℝ}

def weight (i : J) (t : ℝ) (x : Cover D) :=
  C.windows.factor c.partition c.lift (i,t) x

def common (x : Cover D) := C.windows.gauge c.partition c.lift x

theorem corrected_eq (i : J) (t : ℝ) (x : Cover D) :
    c.weight i t x = Inertia.corrected (c.common x) (C.q i) (C.p i) t x.val :=
  C.windows.factor_eq _ _ _ _

theorem fourth (hi : projectBase x ∈ C.U i) (G : Generator (C.q i) (C.p i) x.val t) :
    c.weight i t x ^ 4 = 1 :=
  C.windows.fourth c.partition c.lift (i := (i,t)) (x := x)
    (C.mem_window.mpr ⟨hi,⟨G⟩⟩)

theorem constant (hi : projectBase x ∈ C.U i) (G : Generator (C.q i) (C.p i) x.val t) :
    ∀ᶠ y in 𝓝 x, c.weight i t y = c.weight i t x :=
  C.windows.locally_constant c.partition c.subordinate c.lift (i := (i,t)) (x := x)
    (C.mem_window.mpr ⟨hi,⟨G⟩⟩)

theorem deck (hi : projectBase x ∈ C.U i) (G : Generator (C.q i) (C.p i) x.val t)
    (k : Label d) : c.weight i t (shift k x) = c.weight i t x * c.lift.holonomy k :=
  C.windows.deck c.partition c.subordinate c.lift (i := (i,t)) (x := x)
    (C.mem_window.mpr ⟨hi,⟨G⟩⟩) k

theorem index_unique (c' : C.Choice) (hc : Convex ℝ D) (hn : D.Nonempty) :
    c.lift.index = c'.lift.index := by
  let : ContractibleSpace (Cover D) :=
    (convex_univ.prod hc).contractibleSpace (univ_nonempty.prod hn)
  exact C.windows.index_unique c.subordinate c'.subordinate c.lift c'.lift

end Choice
end BerryTabor.Canonical.Calibration.Configurations
