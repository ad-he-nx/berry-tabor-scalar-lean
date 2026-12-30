module

public import BerryTabor.PhaseBridgeMorse
public import BerryTabor.MorseStationary

@[expose] public section


/-! # Exact phase extraction inside the transverse integral -/

noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p : V × V → V} {s t : ℝ} {a : V × V}
    (G : Generator q p a t) (H : Generator q p a s)
    {m : ℕ} (e : E m ≃L[ℝ] (V × V))

def oscillation (h x : ℝ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (2 * x) / h)

def integral (A : E m → ℂ) (v : V × V) (I : V) (h : ℝ) :=
  ∫ w, A w * oscillation h (difference G H e v I w)

def good (f : (V × V) × E m → ℝ) : Set ((V × V) × E m) :=
  {x | ∀ I : V, 2 * difference G H e x.1 I x.2 =
    2 * residual G x.1 I + (f x - f (x.1,0))}

theorem oscillation_factor {h x y u v : ℝ} (he : 2 * x = 2 * y + (u - v)) :
    oscillation h x = oscillation h y *
      Complex.exp (Complex.I * Real.pi * ((u:ℂ) - v) / h) := by
  have hh := congrArg Complex.ofReal he
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_add,Complex.ofReal_sub] at hh
  unfold oscillation
  rw [← Complex.exp_add,hh]
  congr 1
  ring

theorem extract {A : E m → ℂ} {f : (V × V) × E m → ℝ}
    (v : V × V)
    (hs : ∀ w ∈ Function.support A, (v,w) ∈ good G H e f) (I : V) (h : ℝ) :
    integral G H e A v I h / oscillation h (residual G v I) =
      Morse.wave (Morse.slice f v) A h := by
  apply (div_eq_iff (Complex.exp_ne_zero _)).mpr
  rw [integral,Morse.wave,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with w
  change A w * _ = A w * _ * _
  by_cases hw : A w = 0
  · rw [hw,zero_mul,zero_mul,zero_mul]
  have he := hs w hw I
  rw [oscillation_factor he]
  simp only [Morse.slice,oscillation]
  ring

end BerryTabor.Canonical.PhaseBridge
