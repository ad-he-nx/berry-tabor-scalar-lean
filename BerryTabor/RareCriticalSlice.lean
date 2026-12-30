module

public import BerryTabor.RareCritical

@[expose] public section


/-!
# Smooth compact amplitudes on auxiliary slices

Differentiating a coefficient in an auxiliary direction preserves the
same compact support. On each slice the resulting derivative agrees
with the ordinary derivative used in integration by parts.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Critical

open Nonstationary (Variables directional)

variable {m n : ℕ} {C : Chart n m} {a : Param n m → ℂ}

def slice (a : Param n m → ℂ) (h : ℝ) (x : Variables n) (y : Variables m) :=
  a (h,x,y)

def phaseAt (C : Chart n m) (x : Variables n) (y : Variables m) :=
  C.phase (x,y)

def transverse (i : Fin m) (a : Param n m → ℂ) (p : Param n m) :=
  fderiv ℝ a p (0,0,axis i)

theorem phaseAt_smooth (C : Chart n m) (x : Variables n) :
    ContDiff ℝ ∞ (phaseAt C x) :=
  C.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem consistent.smooth (ha : consistent C a) (h : ℝ) (x : Variables n) :
    ContDiff ℝ ∞ (slice a h x) :=
  ha.1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

theorem consistent.compact (ha : consistent C a) (h : ℝ) (x : Variables n) :
    HasCompactSupport (slice a h x) :=
  HasCompactSupport.of_support_subset_isCompact (C.compact.image continuous_snd) fun y hy =>
    ⟨(x,y),by_contra (fun hn => hy (ha.2 (h,x,y) hn)),rfl⟩

theorem consistent.derivative (ha : consistent C a) (i : Fin m) :
    consistent C (transverse i a) := by
  refine ⟨(ha.1.fderiv_right (by simp)).clm_apply contDiff_const,?_⟩
  intro p hp
  have he : a =ᶠ[𝓝 p] 0 := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (C.compact.isClosed.isOpen_compl.mem_nhds hp)] with q hq
    exact ha.2 q hq
  rw [transverse,he.fderiv_eq]
  simp

theorem phaseAt_derivative (C : Chart n m) (x : Variables n) (y : Variables m) (i : Fin m) :
    fderiv ℝ (phaseAt C x) y (axis i) = gradient C.phase (x,y) i := by
  let f (z : Variables m) := (x,z)
  have he := ((C.smooth.differentiable (by simp)) (f y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  rw [show fderiv ℝ (phaseAt C x) y = _ from he.fderiv]
  rfl

theorem slice_derivative (ha : consistent C a) (h : ℝ) (x : Variables n) (i : Fin m) :
    slice (transverse i a) h x = directional (slice a h x) (axis i) := by
  funext y
  let f (z : Variables m) := (h,x,z)
  have he := ((ha.1.differentiable (by simp)) (f y)).hasFDerivAt.comp y
    ((hasFDerivAt_const h y).prodMk ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)))
  rw [directional,show fderiv ℝ (slice a h x) y = _ from he.fderiv]
  rfl

namespace Vanishing

variable (A : Vanishing C)

def lower (p : Param n m) : ℂ :=
  A.coefficient (timeAxis m) p +
    Complex.I * ∑ i, transverse i (A.coefficient (gradAxis i)) p

theorem lower_consistent : consistent C A.lower := by
  have hv (i : Fin m) := (A.consistent_coefficient (gradAxis i)).derivative i
  refine ⟨(A.consistent_coefficient _).1.add
    (contDiff_const.mul (ContDiff.sum fun i _ => (hv i).1)),?_⟩
  intro p hp
  rw [lower,(A.consistent_coefficient _).2 p hp,Finset.sum_eq_zero (fun i _ => (hv i).2 p hp)]
  simp

end Vanishing
end BerryTabor.Critical
