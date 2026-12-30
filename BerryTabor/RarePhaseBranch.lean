module

public import BerryTabor.RarePhaseCanonical

@[expose] public section


/-!
# Regular phase branches from canonical patches

The kernel is restricted only in the auxiliary coordinates. Its
critical equations, their rank, and the incoming angle used for
the symbol are computed from the generating function.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Critical

variable {m n : ℕ} {O : Set (Base n m)} {φ : Base n m → ℝ} {c : ℝ}

theorem gradient_scaled (hs : ContDiff ℝ ∞ φ) (c : ℝ) :
    gradient (c • φ) = c • gradient φ := by
  funext x i
  have he := ((hs.differentiable (by simp)) x).hasFDerivAt.const_smul c
  rw [gradient,show fderiv ℝ (c • φ) x = _ from he.fderiv]
  rfl

theorem Regular.scale (hs : ContDiff ℝ ∞ φ) (hr : Regular O φ) (hc : c ≠ 0) :
    Regular O (c • φ) := by
  intro x hx hz
  rw [gradient_scaled hs,Pi.smul_apply] at hz
  have ht := hr x hx ((smul_eq_zero.mp hz).resolve_left hc)
  have he := (((gradient_smooth hs).differentiable (by simp)) x).hasFDerivAt.const_smul c
  rw [gradient_scaled hs,show fderiv ℝ (c • gradient φ) x = _ from he.fderiv]
  intro y
  obtain ⟨v,hv⟩ := ht (c⁻¹ • y)
  exact ⟨v,by rw [smul_apply,hv,smul_inv_smul₀ hc]⟩

end BerryTabor.Critical

namespace BerryTabor.Canonical.Patch
open Symbol IntegralActions Toroidal
open Nonstationary (Variables)
open Critical (gradient Base)
open Critical.Regular (Channel Branch)
open Angular (Angle)

variable {m d : ℕ} (e : Variables m ≃L[ℝ] Space d × Space d)
    {q p : Space d × Space d → Space d} {u : Space d × Space d}
    {t : ℝ} {D : Set (Space d)}
    (F : Canonical.Patch q p u t) {Y : Type}

def over (D : Set (Space d)) : Set (Base m m) :=
  F.domain e ∩ {v | (e v.2).2 ∈ D}

theorem open_over (ho : IsOpen D) : IsOpen (F.over e D) :=
  (F.isOpen e).inter (ho.preimage (continuous_snd.comp (e.continuous.comp continuous_snd)))

theorem regular_over (D : Set (Space d)) :
    Critical.Regular (F.over e D) ((2 * Real.pi) • packed e F.S t) :=
  Critical.Regular.scale (smooth_packed e F.smooth _) (fun x hx => F.regular e x hx.1)
    (by positivity)

theorem critical_over {v : Base m m} (hv : v ∈ F.over e D) :
    gradient ((2 * Real.pi) • packed e F.S t) v = 0 ↔
      e v.1 = (q (F.z (e v.2)),(F.z (e v.2)).1) := by
  rw [Critical.gradient_scaled (smooth_packed e F.smooth _),Pi.smul_apply,smul_eq_zero,
    or_iff_right (by positivity : 2 * Real.pi ≠ 0)]
  exact F.critical e hv.1

def channel (ho : IsOpen D) (w : ℝ → Angular.Physical d → Y → Variables m → ℂ) :
    Channel (Angular.Physical d) Y where
  n := m
  m := m
  O := F.over e D
  opened := F.open_over e ho
  phase := (2 * Real.pi) • packed e F.S t
  smooth := (smooth_packed e F.smooth t).const_smul (2 * Real.pi)
  regular := F.regular_over e D
  weight := w

variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

def branch (ho : IsOpen D) (w : ℝ → Angular.Physical d → Y → Variables m → ℂ)
    {ops : Submodule ℂ (Polar.Map (Angular.Physical d) Y)}
    (had : (F.channel e ho w).Admits ops) (b : Polar.Factor D)
    (a : Critical.Param m m → ℂ) (ha : Critical.Smooth (F.over e D) a)
    (c : Base m m → ℂ)
    (hlead : ∀ v ∈ F.over e D, e v.1 = (q (F.z (e v.2)),(F.z (e v.2)).1) →
      a (0,v) = c v * b.f (e v.2).2 (Angular.project (coord d (F.z (e v.2)).1))) :
    Branch ops (fun z : D × Angle d => b.f z.1 z.2) where
  C := F.channel e ho w
  admissible := had
  a := a
  smooth := ha
  position v := (⟨(e v.1.2).2,v.property.1.2⟩,Angular.project (coord d (F.z (e v.1.2)).1))
  factor := c
  leading v hv := hlead v hv.1 ((F.critical_over e (D := D) hv.1).mp hv.2)

end BerryTabor.Canonical.Patch
