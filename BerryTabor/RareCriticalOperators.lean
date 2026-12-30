module

public import BerryTabor.RareCriticalGain
public import BerryTabor.RarePolarTest

@[expose] public section


/-!
# Local graph amplitudes and the principal symbol kernel

The auxiliary integration is performed before the weak pairing in
the configuration and angle variables. The latter can include chart
densities and the two Hilbert test vectors. A class that permits all
compact amplitudes on a patch also permits the amplitude obtained by
the division argument.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Critical

open Nonstationary (Variables osc)

variable {F Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure Channel (F Y : Type) where
  n : ℕ
  m : ℕ
  chart : Chart n m
  weight : ℝ → F → Y → Variables n → ℂ

namespace Channel

variable (C : Channel F Y)

def kernel (a : Param C.n C.m → ℂ) (h : ℝ) (u : F) (v : Y) : ℂ :=
  ∫ x, C.weight h u v x * osc volume (phaseAt C.chart x) (slice a h x) h

omit [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] in
theorem gain (A : Vanishing C.chart) {h : ℝ} (hh : 0 < h) (u : F) (v : Y) :
    C.kernel A.a h u v = h * C.kernel A.lower h u v := by
  rw [kernel,kernel,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [A.gain x hh,mul_left_comm]

def Admits (ops : Submodule ℂ (Polar.Map F Y)) : Prop :=
  ∀ a, consistent C.chart a → ∃ R ∈ ops,
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v, inner ℂ v (R h u) = C.kernel a h u v

end Channel

structure Piece (ops : Submodule ℂ (Polar.Map F Y)) where
  C : Channel F Y
  A : Vanishing C.chart
  admissible : C.Admits ops

def Resolved (ops : Submodule ℂ (Polar.Map F Y)) (T : Polar.Map F Y) : Prop :=
  ∃ (N : ℕ) (p : Fin N → Piece ops),
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v,
      inner ℂ v (T h u) = ∑ i, (p i).C.kernel (p i).A.a h u v

theorem Resolved.divide {ops : Submodule ℂ (Polar.Map F Y)} {T : Polar.Map F Y}
    (ht : Resolved ops T) :
    ∃ R ∈ ops, ∀ᶠ h : ℝ in 𝓝[>] 0, T h = h • R h := by
  obtain ⟨N,p,hp⟩ := ht
  choose R hr he using fun i => (p i).admissible _ (p i).A.lower_consistent
  refine ⟨∑ i, R i,ops.sum_mem fun i _ => hr i,?_⟩
  filter_upwards [hp,eventually_all.mpr he,self_mem_nhdsWithin] with h hp he (hh : 0 < h)
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [hp,Finset.sum_apply,smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),sum_apply,inner_smul_right,
    inner_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [he i u v,(p i).C.gain _ hh]; rfl

end BerryTabor.Critical
