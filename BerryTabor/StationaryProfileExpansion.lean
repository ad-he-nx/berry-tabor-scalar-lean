module

public import BerryTabor.StationaryProfileError
public import BerryTabor.RareSchwartzBound
public import BerryTabor.StationaryFamily

@[expose] public section


/-! # A parameter Taylor expansion with summable frequency error

The direction d stays bounded. The parameter step h may grow by a
factor 1 + ‖w‖, paid for by a corresponding Fourier weight.
-/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]

open Toroidal Rare.Box

namespace Profile

def factor (w : Label m) : ℝ := 1 + ‖integerAction m w‖

theorem factor_pos (w : Label m) : 0 < factor w := by unfold factor; positivity

variable (A : Profile P m)

def expansion {X : Type} (base : X → P) (d : Label m → P) {R : ℝ}
    (hd : ∀ w, ‖d w‖ ≤ R) : Expansion X (Label m) where
  value h x w := A.val (base x) (d w) (integerAction m w) (h*factor w)
  coeff j x w := (factor w : ℂ)^j * A.coeff (base x) (d w) (integerAction m w) j
  error k := by
    obtain ⟨S,hS,he⟩ := (A.iter k).compact_range R
    obtain ⟨B,hB,hb,hf⟩ := frequency_bound k hS
    refine ⟨B,hB,hb,?_⟩
    intro h hh _ x w
    have hp := factor_pos w
    have hv (t) :
        ‖(A.iter k).val (base x) (d w) (integerAction m w) t‖ ≤ B w / (factor w)^k := by
      rw [le_div_iff₀ (pow_pos hp _),mul_comm]
      exact hf _ (he (base x+t • d w) (d w) (hd w)) w
    have hg := A.error (base x) (d w) (integerAction m w) k
      (div_nonneg (hb w) (pow_pos hp _).le) hv (mul_pos hh hp).le
    rw [mul_pow,mul_comm (h^k),← mul_assoc,div_mul_cancel₀ _ (pow_pos hp k).ne'] at hg
    simpa only [series,Complex.ofReal_mul,mul_pow,mul_assoc] using hg

end Profile
end BerryTabor.Stationary
