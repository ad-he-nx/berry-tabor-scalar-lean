module

public import BerryTabor.MaslovWeighted
public import BerryTabor.PhaseBridgeLift

@[expose] public section


/-!
# Branches for periodic canonical maps

The phase weights of independent generators are locally constant
fourth roots of unity and transform under the deck character calculated
from the winding of the angular frame.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Stationary Filter Topology PhaseBridge Set
open Rare.Box (Label)
open scoped Matrix ContDiff RealInnerProductSpace ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {q p : E d × E d → E d}

structure Geometry (D : Set (E d)) (q p : E d × E d → E d) : Prop where
  opened : IsOpen D
  canonical : ∀ x : Cover D, CanonicalAt q p x.val
  position : ∀ k (x : E d × E d), x.2 ∈ D → q (x + (latticeMap d k,0)) = q x
  momentum : ∀ k (x : E d × E d), x.2 ∈ D → p (x + (latticeMap d k,0)) = p x

namespace Geometry

variable (C : Geometry D q p)

abbrev shift (k : Label d) (x : Cover D) :=
  (angleTranslations D (latticeMap d)).shift k x

include C in
theorem matchAt (k : Label d) (x : Cover D) : Match q p q p x.val (latticeMap d k) := by
  have he : ∀ᶠ y : E d × E d in 𝓝 x.val, y.2 ∈ D :=
    continuous_snd.continuousAt.eventually (C.opened.mem_nhds x.property.2)
  exact ⟨he.mono (fun y hy => (C.position k y hy).symm),
    he.mono (fun y hy => (C.momentum k y hy).symm)⟩

theorem angular_cont {g : E d × E d → E d}
    (hg : ∀ x : Cover D, ContDiffAt ℝ ∞ g x.val) :
    Continuous (fun x : Cover D => angularJac g x.val) := by
  refine Continuous.comp (g := angular (ι := Fin d)) (f := fun x : Cover D => fderiv ℝ g x.val)
    continuous_angular ?_
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((hg x).fderiv_right (m := ∞) (by simp)).continuousAt.comp
    (continuous_subtype_val.continuousAt)

def frames : Atlas (angleTranslations D (latticeMap d)) Unit (Fin d) where
  U _ := univ
  isOpen _ := isOpen_univ
  covers _ := ⟨(),mem_univ _⟩
  A _ x := angularJac q x.val
  B _ x := angularJac p x.val
  contA _ := (angular_cont (fun x : Cover D => (C.canonical x).1)).continuousOn
  contB _ := (angular_cont (fun x : Cover D => (C.canonical x).2.1)).continuousOn
  lagrangian _ x _ := angular_lagrangian (ι := Fin d) (C.canonical x).2.2
  overlap k _ _ x _ _ := by
    have hq := (C.matchAt k x).position.fderiv_eq (𝕜 := ℝ)
    have hp := (C.matchAt k x).momentum.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right] at hq hp
    refine ⟨1,1,by simp,by simp,?_,?_⟩
    · simp only [one_mul,mul_one,angularJac,angleTranslations,hq]
    · simp only [one_mul,mul_one,angularJac,angleTranslations,hp]

abbrev Branch := Lift (angleTranslations D (latticeMap d)) (gauss C.canonical)

variable (f : C.Branch) {x : Cover D} {s : ℝ} (H : Generator q p x.val s)

theorem fourth : unitWeight H (f.arg x) ^ 4 = 1 :=
  Atlas.fourth (C := C.frames) (i := ()) (t := s) (x := x)
    f ⟨mem_univ _,generator_regular H⟩

theorem constant_near :
    ∀ᶠ y in 𝓝 x, ∀ G : Generator q p y.val s, unitWeight G (f.arg y) = unitWeight H (f.arg x) := by
  filter_upwards [Atlas.locally_constant (C := C.frames) (i := ()) (t := s) (x := x)
    f ⟨mem_univ _,generator_regular H⟩] with y hy G
  exact hy.choose_spec

theorem transfer (k : Label d) (R : Generator q p (shift k x).val s) :
    unitWeight R (f.arg (shift k x)) = unitWeight H (f.arg x) * f.holonomy k :=
  Atlas.transferred (C := C.frames) (i := ()) (j := ()) (t := s) (x := x)
    f k ⟨mem_univ _,generator_regular H⟩ ⟨mem_univ _,generator_regular R⟩

end Geometry
end BerryTabor.Canonical.Maslov
