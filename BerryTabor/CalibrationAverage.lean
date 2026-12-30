module

public import BerryTabor.MaslovWinding
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section


/-!
# Interpolation of local projection signatures

Individual signatures need not be continuous. We require only that
their differences on a double overlap be locally constant and even.
A subordinate partition interpolates the differences. No particular
local configuration chart is required to cover the base.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration
open Filter Topology Set Real Maslov

variable {X Y J Λ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup Λ]

structure Windows (T : Translations Λ X) (Y J : Type*) [TopologicalSpace Y] where
  base : X → Y
  continuous : Continuous base
  invariant : ∀ k x, base (T.shift k x) = base x
  U : J → Set Y
  opened : ∀ i, IsOpen (U i)
  cover : ∀ y, ∃ i, y ∈ U i
  sig : J → X → ℝ
  periodic : ∀ k i x, base x ∈ U i → sig i (T.shift k x) = sig i x
  constant : ∀ i j x, base x ∈ U i → base x ∈ U j →
    ∀ᶠ z in 𝓝 x, sig i z - sig j z = sig i x - sig j x
  even : ∀ i j x, base x ∈ U i → base x ∈ U j →
    Circle.exp (π * (sig i x - sig j x)) = 1

namespace Windows
variable {T : Translations Λ X} (W : Windows T Y J)
    (ρ : PartitionOfUnity J Y univ) (hρ : ρ.IsSubordinate W.U) {i j : J} {x : X}

theorem partition [NormalSpace Y] [ParacompactSpace Y] :
    ∃ ρ : PartitionOfUnity J Y univ, ρ.IsSubordinate W.U :=
  PartitionOfUnity.exists_isSubordinate isClosed_univ W.U W.opened
    (fun y _ => mem_iUnion.mpr (W.cover y))

def average (x : X) := ∑ i ∈ ρ.finsupport (W.base x), ρ i (W.base x) * W.sig i x

include hρ in
theorem average_shift (k : Λ) (x : X) :
    W.average ρ (T.shift k x) = W.average ρ x := by
  simp only [average,W.invariant]
  apply Finset.sum_congr rfl
  intro i hi
  have hm := (ρ.mem_fintsupport_iff (W.base x) i).mp (ρ.finsupport_subset_fintsupport _ hi)
  rw [W.periodic k i x (hρ i hm)]

theorem average_sum (x : X) {I : Finset J} (hi : ρ.finsupport (W.base x) ⊆ I) :
    W.average ρ x = ∑ i ∈ I, ρ i (W.base x) * W.sig i x := by
  apply Finset.sum_subset hi
  intro j _ hj
  have hz : ρ j (W.base x) = 0 := by
    by_contra hn
    exact hj ((ρ.mem_finsupport _).mpr hn)
  rw [hz,zero_mul]

include hρ in
theorem difference_near (hj : W.base x ∈ W.U j) :
    ∀ᶠ z in 𝓝 x, W.average ρ z - W.sig j z =
      ∑ i ∈ ρ.fintsupport (W.base x), ρ i (W.base z) * (W.sig i x - W.sig j x) := by
  let I := ρ.fintsupport (W.base x)
  have he : ∀ᶠ z in 𝓝 x, ∀ i ∈ I, W.sig i z - W.sig j z = W.sig i x - W.sig j x :=
    (eventually_all_finset I).mpr (fun i hi =>
      W.constant i j x (hρ i ((ρ.mem_fintsupport_iff _ i).mp hi)) hj)
  filter_upwards [W.continuous.continuousAt.eventually (ρ.eventually_finsupport_subset _),he]
    with z hz hu
  rw [W.average_sum ρ z hz]
  calc
    _ = ∑ i ∈ I, ρ i (W.base z) * (W.sig i z - W.sig j z) := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,I,
        ρ.sum_finsupport' (mem_univ _) hz,one_mul]
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [hu i hi]

include hρ in
theorem difference_continuous (hj : W.base x ∈ W.U j) :
    ContinuousAt (fun z => W.average ρ z - W.sig j z) x := by
  have he := W.difference_near ρ hρ hj
  exact (Continuous.continuousAt (continuous_finsetSum _ fun i _ =>
    ((ρ i).continuous.comp W.continuous).mul continuous_const)).congr_of_eventuallyEq he

end Windows
end BerryTabor.Canonical.Calibration
