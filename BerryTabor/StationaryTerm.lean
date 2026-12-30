module

public import BerryTabor.MorseStationary
public import BerryTabor.StationaryShift

@[expose] public section


/-! # Finite sums of local oscillatory representations

The transverse phase and amplitude may depend on the action and the
difference frequency. A summable majorant is factored from each amplitude.
Only compactness of the remaining family in the Schwartz topology after
the change of coordinates is required.
-/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology

variable {X W : Type*}


open scoped ContDiff

structure Term (X W : Type*) where
  power : ℕ
  m : ℕ
  phase : X → W → E m → ℝ
  chart : ∀ x w, Morse.Chart (phase x w)
  sign : Fin m → ℝ
  signature : ∀ x w, (chart x w).q = sign
  signs : ∀ i, sign i = -1 ∨ sign i = 1
  weight : W → ℂ
  summable : Summable (fun w => ‖weight w‖)
  amplitude : X → W → E m → ℂ
  compact : ∀ x w, HasCompactSupport (amplitude x w)
  inside : ∀ x w, tsupport (amplitude x w) ⊆ (chart x w).domain
  smooth : ∀ x w, ContDiff ℝ ∞ (amplitude x w)
  bounded : ∃ S : Set (Amp m), IsCompact S ∧ ∀ x w,
    (chart x w).amplitude (compact x w) (inside x w) (smooth x w) ∈ S

namespace Term
variable (p : Term X W)

def reduced (x : X) (w : W) :=
  (p.chart x w).amplitude (p.compact x w) (p.inside x w) (p.smooth x w)

def piece : Piece X W where
  m := p.m
  q := p.sign
  regular i := by rcases p.signs i with hi|hi <;> rw [hi] <;> norm_num
  weight := p.weight
  summable := p.summable
  amplitude := p.reduced
  compact := p.bounded

/-- The actual local oscillatory integral, including the classical power. -/
def eval (h : ℝ) (x : X) (w : W) : ℂ :=
  (h:ℂ)^p.power * (p.weight w * (Morse.wave (p.phase x w) (p.amplitude x w) h /
    prefactor (width p.sign h)))

/-- The critical jet of a single term. -/
def symbol (i : ℕ) (x : X) (w : W) : ℂ :=
  if p.power ≤ i then p.weight w * jet p.sign (p.reduced x w) (i - p.power) else 0

def expansion := p.piece.expansion.higher p.power

theorem entry (h : ℝ) (x : X) (w : W) :
    p.expansion.value h x w = p.eval h x w := by
  rw [expansion,Expansion.higher_value,eval,(p.chart x w).change (p.inside x w),p.signature]
  rfl

theorem coefficient (i : ℕ) (x : X) (w : W) :
    p.expansion.coeff i x w = p.symbol i x w := by
  rw [expansion,Expansion.higher_coeff]
  rfl

theorem leading (x : X) (w : W) (hp : p.power = 0) : p.symbol 0 x w =
    p.weight w * ((p.chart x w).density 0 • p.amplitude x w 0) := by
  simp only [symbol,hp,le_refl,ite_true,Nat.sub_zero,jet_zero,reduced,
    Morse.Chart.amplitude_zero]

end Term
end BerryTabor.Stationary
