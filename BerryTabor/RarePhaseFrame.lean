module

public import BerryTabor.RarePhasePatches
public import BerryTabor.RareRapidClassicalEgorov

@[expose] public section


/-!
# From phase-column data to the right graph module

A and PA are each a finite collection of weak graph pieces plus a
negligible error. The only required closure of the space is inclusion
of arbitrary smooth compact amplitudes on those pieces and negligible
families. The scalar right action follows by exact translation.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal
open RapidModes (TestCut)
open Angular (actionOperator Angle)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {d : ℕ} {D : Set (Space d)} {θ : Offset d}
    {ops : Submodule ℂ (Polar.Map (Angular.Physical d) Y)}
    {A L T : Polar.Map (Angular.Physical d) Y}

def Negligible (T : Polar.Map (Angular.Physical d) Y) : Prop :=
  ∀ K, Polar.small K T

theorem Negligible.after (ht : Negligible T)
    {B : Family (Operators (Angular.Physical d))} (hb : Remainder 0 B) :
    Negligible (Polar.after T B) := by
  intro K
  obtain ⟨C,hC,hc⟩ := ht K
  obtain ⟨D,hD,hd⟩ := hb
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hc,hd] with h hc hd
  rw [pow_zero,mul_one] at hd
  exact ((T h).opNorm_comp_le (B h)).trans
    ((mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg _).trans hc)).trans_eq (by ring))

def Includes (ops : Submodule ℂ (Polar.Map (Angular.Physical d) Y)) : Prop :=
  ∀ T, Negligible T → T ∈ ops

def Assembly (D : Set (Space d)) (θ : Offset d)
    (ops : Submodule ℂ (Polar.Map (Angular.Physical d) Y))
    (T : Polar.Map (Angular.Physical d) Y) : Prop :=
  ∃ (N : ℕ) (p : Fin N → Piece D θ ops), Negligible (T - ∑ i, (p i).T)

theorem after_sub_sum {N : ℕ} (p : Fin N → Polar.Map (Angular.Physical d) Y)
    (T : Polar.Map (Angular.Physical d) Y) (B : Family (Operators (Angular.Physical d))) :
    Polar.after (T - ∑ i, p i) B = Polar.after T B - ∑ i, Polar.after (p i) B := by
  funext h
  apply ContinuousLinearMap.ext
  intro x
  simp only [Polar.after,Pi.sub_apply,Finset.sum_apply,ContinuousLinearMap.comp_apply,
    sub_apply,sum_apply]

theorem Assembly.cut (ht : Assembly D θ ops T) (hi : Includes ops) (c : TestCut D) :
    Polar.after T (actionOperator θ c) ∈ ops := by
  obtain ⟨N,p,hp⟩ := ht
  have he := hi _ (hp.after ((c.bound θ).pull (torusUnitary d)))
  rw [after_sub_sum] at he
  exact (ops.sub_mem_iff_left (ops.sum_mem fun i _ => (p i).cut c)).mp he

theorem Assembly.right (ht : Assembly D θ ops A) (hi : Includes ops)
    (ho : IsOpen D) (ha : Polar.small 0 A) (b : Polar.Factor D) :
    b.lift θ A ∈ ops := by
  obtain ⟨N,p,hp⟩ := ht
  obtain ⟨c,hc⟩ := b.tail θ ho ha
  have ht := hp.after ((RapidModes.quant_bound θ b.rapid).pull (torusUnitary d))
  have he := hi _ (ht.after ((c.bound θ).pull (torusUnitary d)))
  rw [after_sub_sum,after_sub_sum] at he
  have hm : Polar.after (b.lift θ A) (actionOperator θ c) ∈ ops :=
    (ops.sub_mem_iff_left (ops.sum_mem fun i _ => (p i).lift b c)).mp he
  exact (ops.sub_mem_iff_left hm).mp (hi _ hc)

structure Frame (D : Set (Space d)) (θ : Offset d)
    (A L : Polar.Map (Angular.Physical d) Y) where
  ops : Submodule ℂ (Polar.Map (Angular.Physical d) Y)
  includes : Includes ops
  first : Assembly D θ ops A
  second : Assembly D θ ops L
  loss : ℕ
  localTest : ∀ T ∈ ops, ∃ b : Polar.Factor D,
    Critical.Regular.Weighted loss ops T (fun z : D × Angle d => b.f z.1 z.2) ∧
    Nonempty (Polar.Test θ A T D (fun z => b.f z.1 z.2))

def Frame.space (M : Frame D θ A L) (ho : IsOpen D) (ha : Polar.small 0 A) :
    Polar.RightSpace θ A D where
  ops := M.ops
  loss := M.loss
  right := M.first.right M.includes ho ha
  localTest := M.localTest

theorem Frame.kernels (M : Frame D θ A L) (ho : IsOpen D) (ha : Polar.small 0 A)
    (b : TestCut D) : ∃ R : Polar.RightSpace θ A D, Polar.after L (actionOperator θ b) ∈ R.ops :=
  ⟨M.space ho ha,M.second.cut M.includes b⟩

end BerryTabor.PhaseShift
