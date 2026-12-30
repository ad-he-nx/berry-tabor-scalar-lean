module

public import BerryTabor.StationaryTerm

@[expose] public section


/-! # Finite sums with varying transverse dimension and signature -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology

variable {X W : Type*}


variable {ι : Type*} [Fintype ι]

def assemble (p : ι → Term X W) : Expansion X W where
  value h x w := ∑ i, (p i).eval h x w
  coeff j x w := ∑ i, (p i).symbol j x w
  error k := by
    choose B hB hb he using fun i => (p i).expansion.error k
    refine ⟨fun w => ∑ i, B i w,?_,fun w => Finset.sum_nonneg fun i _ => hb i w,?_⟩
    · exact summable_sum fun i _ => hB i
    intro h hh hh' x w
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range k),← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa only [Term.entry,Term.coefficient] using he i h hh hh' x w

end BerryTabor.Stationary
