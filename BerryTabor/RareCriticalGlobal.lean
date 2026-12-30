module

public import BerryTabor.RareCriticalLocal

@[expose] public section


/-!
# Exact division by the semiclassical parameter

For a compactly supported smooth amplitude vanishing on the critical
set at h = 0, the oscillatory integral over the auxiliary variables
is exactly h times another integral in the same class. The new
amplitude has compact support in the prescribed open phase domain.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Critical

variable {m n : ℕ} {a : Param n m → ℂ} {φ : Base n m → ℝ} {O : Set (Base n m)}

theorem reduce_finset {ι : Type} (χ : ι → Base n m → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hred : ∀ i a, Smooth O a → ZeroOnCritical φ a → Reduced O φ (localize (χ i) a))
    (t : Finset ι) (ha : Smooth O a) (hz : ZeroOnCritical φ a)
    (ht : ∀ p, (∀ i ∈ t, χ i p.2 ≠ 1) → a p = 0) : Reduced O φ a := by
  classical
  induction t using Finset.induction_on generalizing a with
  | empty =>
    have he : a = 0 := funext (fun p => ht p (by simp))
    rw [he]
    exact Reduced.zero
  | @insert i t _ ih =>
    have hc : ContDiff ℝ ∞ (1 - χ i) := contDiff_const.sub (hχ i)
    have ht' (p : Param n m) (hp : ∀ j ∈ t, χ j p.2 ≠ 1) :
        localize (1 - χ i) a p = 0 := by
      by_cases he : χ i p.2 = 1
      · simp [localize,he]
      · have hv : a p = 0 := ht p (by simpa [he] using And.intro he hp)
        rw [localize,hv,smul_zero]
    rw [localize_sum (χ i) a]
    exact Reduced.add hφ (ha.localize (hχ i)) (ha.localize hc) (hred i a ha hz)
      (ih (ha.localize hc) (hz.localize _) ht')

theorem reduce (hφ : ContDiff ℝ ∞ φ) (ho : IsOpen O) (hr : Regular O φ)
    (ha : Smooth O a) (hz : ZeroOnCritical φ a) : Reduced O φ a := by
  obtain ⟨K,hK,hc,h⟩ := ha.compact
  choose χ hχ he hred using fun i : K => local_reduce hφ ho hr i.1 (hK i.2)
  let V (i : K) := interior {x | χ i x = 1}
  have hs : K ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (he ⟨x,hx⟩)⟩
  obtain ⟨s,hsub⟩ := hc.elim_finite_subcover V (fun _ => isOpen_interior) hs
  refine reduce_finset χ hφ hχ hred s ha hz ?_
  intro p hp
  apply h
  intro hK'
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hsub hK')
  exact hp i hi (show p.2 ∈ {x | χ i x = 1} from interior_subset hi')

end BerryTabor.Critical
