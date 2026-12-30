module

public import BerryTabor.CanonicalEmission
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section


/-!
# Compact chirp transforms of individual states

A frequency cutoff on the transformed side and a spatial cutoff on
the return give a compact left symbol. Its principal action is exactly
the identity near the selected piece of phase space.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
open Bilinear (oscillation)

variable {d : ℕ}


def emit (φ : Point d → ℝ) (A : Input d → ℂ) (h : ℝ) (J x : E d) :=
  ∫ z : E d, Left.wave φ A h (z,J) x

def chirp (t : ℝ) (x : E d) := (2*t)⁻¹ * ⟪x,x⟫

def tilted (φ : Point d → ℝ) (t : ℝ) (p : Point d) := φ p + chirp t p.1

def symbol (k : ℝ × E d → ℂ) (χ : E d → ℂ) (t : ℝ) (u : Left.Data d) :=
  k (u.1,u.2.1) * χ (t • u.2.2)

def test (S : E d × E d → ℝ) (t : ℝ) (φ : Point d → ℝ) (A : Input d → ℂ)
    (h : ℝ) (J y : E d) :=
  ∫ b : E d × E d, A (h,b.1,b.2,J) *
    oscillation h (φ (b.1,b.2,J) - phase S t (b.1,y,J))

def synthesis (S : E d × E d → ℝ) (t : ℝ) (φ : Point d → ℝ) (A : Input d → ℂ)
    (k : ℝ × E d → ℂ) (χ : E d → ℂ) (h : ℝ) (J x : E d) :=
  (k (h,x) * ((t:ℂ)^d)⁻¹) *
    ((∫ y, χ y * test S t φ A h J y * oscillation h (phase S t (x,y,J))) / (h:ℂ)^d)

variable {φ : Point d → ℝ} {A : Input d → ℂ} {k : ℝ × E d → ℂ} {χ : E d → ℂ} {t : ℝ}

theorem tilted_smooth (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    ContDiff ℝ ∞ (tilted φ t) :=
  hφ.add (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_fst))

theorem symbol_smooth (hk : ContDiff ℝ ∞ k) (hχ : ContDiff ℝ ∞ χ) (t : ℝ) :
    ContDiff ℝ ∞ (symbol k χ t) := by
  unfold symbol
  fun_prop

theorem symbol_compact (hk : HasCompactSupport k) (hχ : HasCompactSupport χ) (ht : t ≠ 0) :
    HasCompactSupport (symbol k χ t) := by
  let f (z : (ℝ × E d) × E d) := (z.1.1,z.1.2,t⁻¹ • z.2)
  refine HasCompactSupport.of_support_subset_isCompact ((hk.prod hχ).image
    (show Continuous f by unfold f; fun_prop)) ?_
  intro u hu
  exact ⟨((u.1,u.2.1),t • u.2.2),⟨subset_closure (left_ne_zero_of_mul hu),
    subset_closure (right_ne_zero_of_mul hu)⟩,by simp [f,inv_smul_smul₀ ht]⟩

theorem emit_eq (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ A)
    (h : ℝ) (J x : E d) :
    emit φ A h J x = Left.packet (volume.prod (Measure.dirac J)) φ A h x := by
  let f (z : E d × E d) := Left.wave φ A h z x
  have hc : Continuous f := by
    have hc := ha.continuous
    have hd := hφ.continuous
    unfold f Left.wave Bilinear.oscillation
    fun_prop
  change _ = ∫ z, f z ∂volume.prod (Measure.dirac J)
  rw [Measure.prod_dirac,integral_map (by fun_prop) hc.aestronglyMeasurable]
  rfl

theorem phase_identity (S : E d × E d → ℝ) (φ : Point d → ℝ) (ht : t ≠ 0)
    (J x z v w : E d) :
    tilted φ t (x+v,z,J) + -⟪w,v⟫ + -chirp t x =
      φ (x+v,z,J) - phase S t (x+v,t • w,J) + phase S t (x,t • w,J) := by
  simp only [tilted,phase,chirp,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm v w]
  field_simp
  ring

end BerryTabor.Canonical.Transport.Rephase
