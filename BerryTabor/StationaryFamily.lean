module

public import BerryTabor.StationaryGerm

@[expose] public section


/-! # Families of stationary phase integrals with summable frequency control

The parameters x and w can later be the action midpoint and the
difference frequency. Each term has its own integration dimension and
signature. Neither the order K nor the critical jet is fixed by the data.
-/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology

variable {X W : Type*}


/-- A local amplitude after pulling back to quadratic coordinates and
factoring a summable frequency weight. -/
structure Piece (X W : Type*) where
  m : ℕ
  q : Fin m → ℝ
  regular : ∀ i, q i ≠ 0
  weight : W → ℂ
  summable : Summable (fun w => ‖weight w‖)
  amplitude : X → W → Amp m
  compact : ∃ S : Set (Amp m), IsCompact S ∧ ∀ x w, amplitude x w ∈ S

/-- A function of h and its local coefficients. -/
structure Expansion (X W : Type*) where
  value : ℝ → X → W → ℂ
  coeff : ℕ → X → W → ℂ
  error : ∀ k : ℕ, ∃ B : W → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x w,
      ‖value h x w - ∑ j ∈ Finset.range k, (h:ℂ)^j * coeff j x w‖ ≤ B w * h^k

def Piece.expansion (p : Piece X W) : Expansion X W where
  value h x w := p.weight w * integral p.q (p.amplitude x w) h
  coeff j x w := p.weight w * jet p.q (p.amplitude x w) j
  error k := by
    obtain ⟨S,hS,hs⟩ := p.compact
    obtain ⟨B,hB,h⟩ := uniform p.q p.regular k hS

    refine ⟨_,p.summable.mul_right B,fun _ => mul_nonneg (norm_nonneg _) hB,?_⟩
    intro t ht _ x w
    simp only [mul_left_comm _ (p.weight w),← Finset.mul_sum,← mul_sub,norm_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _ (hs x w) t ht) (norm_nonneg _)

namespace Expansion

def add (f g : Expansion X W) : Expansion X W where
  value h x w := f.value h x w + g.value h x w
  coeff j x w := f.coeff j x w + g.coeff j x w
  error k := by
    obtain ⟨B,hB,hb,he⟩ := f.error k
    obtain ⟨C,hC,hc,hf⟩ := g.error k
    refine ⟨_,hB.add hC,fun w => add_nonneg (hb w) (hc w),?_⟩
    intro t ht ht' x w
    simp only [mul_add,Finset.sum_add_distrib,add_mul,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (he t ht ht' x w) (hf t ht ht' x w))

def zero : Expansion X W where
  value _ _ _ := 0
  coeff _ _ _ := 0
  error k := ⟨fun _ => 0,summable_zero,fun _ => le_rfl,by simp⟩

end Expansion
end BerryTabor.Stationary
