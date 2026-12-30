module

public import BerryTabor.LocalCalibrationAtom
public import BerryTabor.MatchingLocalFourierPeriodic

@[expose] public section


/-!
# Smooth angular weights on an action family

A function supported in the interior of a single angular cell extends
periodically. We retain the action variable throughout the extension.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}

open FourierLocal Angular

def down (x : E d × E d) := (torus x.1,x.2)

def sectionAt (o : Rare.Box.Point d) (a : Angle d × E d) := (rep o a.1,a.2)

theorem down_section (o : Rare.Box.Point d) (x : Angle d × E d) :
    down (sectionAt o x) = x := Prod.ext (torus_rep _ _) rfl

theorem section_down (o : Rare.Box.Point d) {x : E d × E d} (hx : x.1 ∈ cell o) :
    sectionAt o (down x) = x := Prod.ext (rep_torus hx) rfl

theorem down_continuous : Continuous (down (d := d)) :=
  (torus_continuous.comp continuous_fst).prodMk continuous_snd

theorem down_quotient : Topology.IsQuotientMap (down (d := d)) := by
  have ho : IsOpenMap (down (d := d)) :=
    ((project_open d).comp (coord d).toHomeomorph.isOpenMap).prodMap
      (show IsOpenMap (id : E d → E d) from fun s hs => by rwa [image_id])
  exact ho.isQuotientMap down_continuous (fun x => ⟨_,down_section 0 x⟩)

structure Weight (d : ℕ) where
  origin : Rare.Box.Point d
  f : E d × E d → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  inside : ∀ x ∈ tsupport f, x.1 ∈ interior (cell origin)

namespace Weight
variable (W : Weight d)

def value := W.f ∘ sectionAt W.origin
def periodic := W.value ∘ down

theorem at_cell {x : E d × E d} (hx : x.1 ∈ cell W.origin) :
    W.f x = W.value (down x) := by
  rw [value,Function.comp_apply,section_down _ hx]

theorem outside_cell {x : E d × E d} (hx : x.1 ∉ cell W.origin) :
    W.f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (interior_subset (W.inside x h)))

theorem smooth_periodic : ContDiff ℝ ∞ W.periodic := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : down x ∈ down '' tsupport W.f
  · obtain ⟨y,hy,he⟩ := hx
    let g (z : E d × E d) := (z.1 - x.1 + y.1,z.2)
    have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
    have hg' : g x = y := by
      have hh := congrArg Prod.snd he
      change y.2 = x.2 at hh
      simp [g,← hh]
    have hy' : (g x).1 ∈ interior (cell W.origin) := by rw [hg']; exact W.inside y hy
    apply (W.smooth.comp hg).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hg.continuous.fst.continuousAt.eventually (isOpen_interior.mem_nhds hy')]
      with z hz
    have ht (w v : E d) : torus (w+v) = torus w + torus v := by
      rw [torus,map_add,project_add]; rfl
    have he' : torus y.1 = torus x.1 := congrArg Prod.fst he
    have hz' : down (g z) = down z := by
      refine Prod.ext ?_ rfl
      change torus ((z.1-x.1)+y.1) = torus z.1
      rw [ht,he',← ht,sub_add_cancel]
    change W.value (down z) = W.f (g z)
    rw [W.at_cell (interior_subset hz),hz']
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [down_continuous.continuousAt.eventually
    ((W.compact.image down_continuous).isClosed.isOpen_compl.mem_nhds hx)] with z hz
  change W.f (sectionAt W.origin (down z)) = 0
  exact image_eq_zero_of_notMem_tsupport
    (fun hn => hz ⟨sectionAt W.origin (down z),hn,down_section _ _⟩)

theorem continuous_value : Continuous W.value :=
  down_quotient.continuous_iff.mpr W.smooth_periodic.continuous

def mask (x : E d) : C(Angle d,ℂ) :=
  ⟨fun y => (W.value (y,x) : ℂ),Complex.continuous_ofReal.comp
    (W.continuous_value.comp (continuous_id.prodMk continuous_const))⟩

def multiply (V : Weight d) : Weight d where
  origin := W.origin
  f := W.f * (1 - V.periodic)
  smooth := W.smooth.mul (contDiff_const.sub V.smooth_periodic)
  compact := W.compact.mul_right
  inside x hx := W.inside x (tsupport_mul_subset_left hx)

theorem multiply_sub (V : Weight d) : tsupport (W.multiply V).f ⊆ tsupport W.f :=
  tsupport_mul_subset_left

theorem multiply_value (V : Weight d) (a : Angle d × E d) :
    (W.multiply V).value a = W.value a * (1 - V.value a) := by
  change W.value a * (1 - V.value (down (sectionAt W.origin a))) = _
  rw [down_section]

end Weight
end BerryTabor.Canonical.Unity
