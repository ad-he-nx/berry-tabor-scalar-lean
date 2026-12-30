module

public import BerryTabor.CalibrationWindows
public import BerryTabor.ChangeSignaturePatches

@[expose] public section


/-!
# Gluing the Liouville primitive

The pulled-back Liouville forms agree on all coordinate overlaps.
Their common value is closed and deck invariant, so normalized basic
periods give a single periodic primitive on the whole angle cover.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations
open Set Filter Topology Stationary IntegralActions Toroidal Maslov
open Transport Transport.Inertia Maslov.Geometry
open Rare.Box (Label)
open scoped ContDiff

variable {d : ℕ} {D : Set (E d)} {J : Type*} (C : Configurations D J)
    {i : J} {x : Cover D}

open scoped Classical in
def form (y : E d × E d) : E d × E d →L[ℝ] ℝ :=
  if hy : y ∈ univ ×ˢ D then
    let j := (C.covers (projectBase (D := D) ⟨y,hy⟩)).choose
    liouville (C.q j) (C.p j) y
  else 0

theorem form_eq (hi : projectBase x ∈ C.U i) :
    C.form x.val = liouville (C.q i) (C.p i) x.val := by
  obtain ⟨F,hF⟩ := C.change i _ x hi (C.covers _).choose_spec
  rw [form,dite_eq_left x.property]
  exact liouville_change (C.canonical i x hi) hF

theorem form_germ (hi : projectBase x ∈ C.U i) :
    C.form =ᶠ[𝓝 x.val] liouville (C.q i) (C.p i) := by
  filter_upwards [C.domain_near hi] with y hy
  obtain ⟨hm,hj⟩ := hy
  exact C.form_eq (x := ⟨y,hm⟩) hj

theorem form_periodic (k : Label d) (x : Cover D) : C.form (shift k x).val = C.form x.val := by
  obtain ⟨i,hi⟩ := C.covers (projectBase x)
  have hj : projectBase (shift k x) ∈ C.U i := by rwa [projectBase_shift]
  rw [C.form_eq hj,C.form_eq hi]
  have hm := C.lifted_match hi k
  exact liouville_translate (v := latticeMap d k) hm.position.symm hm.momentum.eq_of_nhds.symm

theorem form_smooth (x : Cover D) : ContDiffAt ℝ ∞ C.form x.val := by
  obtain ⟨i,hi⟩ := C.covers (projectBase x)
  exact (C.canonical i x hi).liouville_smooth.congr_of_eventuallyEq (C.form_germ hi)

theorem form_closed (x : Cover D) (v w : E d × E d) :
    fderiv ℝ C.form x.val v w = fderiv ℝ C.form x.val w v := by
  obtain ⟨i,hi⟩ := C.covers (projectBase x)
  rw [(C.form_germ hi).fderiv_eq]
  exact (C.canonical i x hi).liouville_closed v w

structure Primitive (C : Configurations D J) where
  S : E d × E d → ℝ
  derivative : ∀ x ∈ univ ×ˢ D, HasFDerivAt S (C.form x) x
  periodic : PeriodicPrimitive S D

theorem primitive (hc : Convex ℝ D) (x₀ J₀ : E d) (h₀ : J₀ ∈ D)
    (hz : ∀ i, cycleIntegral C.form x₀ J₀ (Pi.basisFun ℤ (Fin d) i) = 0) :
    Nonempty C.Primitive := by
  have hd : DifferentiableOn ℝ C.form (univ ×ˢ D) :=
    fun x hx => ((C.form_smooth ⟨x,hx⟩).differentiableAt (by simp)).differentiableWithinAt
  have hs : ∀ x ∈ univ ×ˢ D, ∀ v w, fderiv ℝ C.form x v w =
      fderiv ℝ C.form x w v := fun x hx => C.form_closed ⟨x,hx⟩
  have ht (k : Label d) (x I : E d) (hI : I ∈ D) :
      C.form (x + (integerAction d k : E d),I) = C.form (x,I) := by
    have hu := C.form_periodic k ⟨(x,I),mem_univ _,hI⟩
    change C.form ((x,I) + (latticeMap d k,0)) = C.form (x,I) at hu
    rw [Prod.mk_add_mk,add_zero] at hu
    exact hu
  obtain ⟨S,hS,hP⟩ := periodic_primitive C.opened hc hd hs ht x₀ J₀ h₀ hz
  exact ⟨⟨S,hS,hP⟩⟩

theorem Primitive.aligned {C : Configurations D J} (R : C.Primitive)
    (hi : projectBase x ∈ C.U i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ G : Patch (C.q i) (C.p i) x.val t, Deck.Aligned G R.S := by
  apply Deck.aligned_patches (C.canonical_near hi)
  filter_upwards [(isOpen_univ.prod C.opened).mem_nhds x.property,C.form_germ hi] with y hy he
  rw [← he]
  exact R.derivative y hy

end BerryTabor.Canonical.Calibration.Configurations
