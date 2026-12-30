module

public import BerryTabor.ChangeSignaturePrincipal
public import BerryTabor.MaslovTwisted

@[expose] public section


/-!
# Translated nonlinear overlaps

The two original phases may be centered at different lifts and written
in different physical coordinates. The global angular offset cancels
the extra character exactly at every sampled right action.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology Stationary Maslov Maslov.Geometry MeasureTheory
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate RealInnerProductSpace

variable {d : ℕ} {a : E d × E d} {s t : ℝ} {q p Q P Q' P' : E d × E d → E d}
    {δ : E d} (G : Generator q p a t)
    (R : Generator Q' P' (a+(δ,0)) s) (F : E d → E d)

/-- Pairing before changing the angular lift. -/
def original (A : Data d → ℂ) (h : ℝ) (I J : E d) :=
  ∫ η : E d, ∫ r : E d × E d, A (Transport.index (project q p t a) (h,η,I,J),r) *
    Bilinear.oscillation h (phase R.S s (F r.1,r.2,J) - phase G.S t (r.1,η,I))

theorem original_factor (m : PhaseBridge.Match Q P Q' P' a δ)
    (A : Data d → ℂ) (h : ℝ) (I J : E d) :
    original G R F A h I J =
      mixed G (PhaseBridge.liftGenerator R m 0) F A h I J *
        PhaseBridge.oscillation h (⟪J,δ⟫ + 0) := by
  unfold original mixed
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with η
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with r
  let L := PhaseBridge.liftGenerator R m 0
  have he : phase R.S s (F r.1,r.2,J) - phase G.S t (r.1,η,I) =
      (phase L.S s (F r.1,r.2,J) - phase G.S t (r.1,η,I)) + (⟪J,δ⟫ + 0) := by
    simp only [phase,L,PhaseBridge.liftGenerator,PhaseBridge.adjusted]
    ring
  rw [he,mul_assoc]
  exact congrArg (fun z : ℂ => A _ * z) (PhaseBridge.oscillation_add _ _ _)

variable {D : Set (E d)} {q₀ p₀ : E d × E d → E d}
    (C : Geometry D q₀ p₀) (f : C.Branch) {x : Cover D} (k : Label d)

def weightedOriginal (G : Generator q p x.val t)
    (R : Generator Q' P' (shift k x).val s)
    (A : Data d → ℂ) (h : ℝ) (I J : E d) : ℂ :=
  conj (chartWeight C f q p t x : ℂ) * (chartWeight C f Q' P' s (shift k x) : ℂ) *
    original (δ := latticeMap d k) G R F A h I J

theorem weighted_original (G : Generator q p x.val t)
    (R : Generator Q' P' (shift k x).val s)
    (m : PhaseBridge.Match Q P Q' P' x.val (latticeMap d k))
    (A : Data d → ℂ) {h : ℝ} (hh : 0 < h) (I J : E d) (hj : onLattice C f J h) :
    weightedOriginal F C f k G R A h I J =
      conj (chartWeight C f q p t x : ℂ) * (chartWeight C f Q P s x : ℂ) *
      mixed G (PhaseBridge.liftGenerator R m 0) F A h I J := by
  have he := original_factor G R F m A h I J
  rw [weightedOriginal,he,chartWeight_shift C f k s m,Circle.coe_mul]
  have hc := C.lattice_cancellation f k hh hj
  calc
    _ = (conj (chartWeight C f q p t x : ℂ) * (chartWeight C f Q P s x : ℂ) *
      mixed G (PhaseBridge.liftGenerator R m 0) F A h I J) *
      (PhaseBridge.oscillation h (⟪J,latticeMap d k⟫ + 0) * (f.holonomy k : ℂ)) := by ac_rfl
    _ = _ := by rw [hc,mul_one]

end BerryTabor.Canonical.Transport.Inertia
