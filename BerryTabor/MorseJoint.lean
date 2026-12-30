module

public import BerryTabor.MorseChart
public import BerryTabor.MorseFiber

@[expose] public section


/-! # A common family of Morse charts with smoothly varying coordinates -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology Stationary MeasureTheory
open scoped ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E m → ℝ}

structure Joint (f : P × E m → ℝ) where
  q : Fin m → ℝ
  signs : ∀ i, q i = -1 ∨ q i = 1
  e : OpenPartialHomeomorph (P × E m) (P × E m)
  first : ∀ z, (e z).1 = z.1
  origin : ∀ p, e (p,0) = (p,0)
  D : Set (P × E m)
  opened : IsOpen D
  center : 0 ∈ D
  target : D ⊆ e.target
  zero_source : ∀ p : P, (p,0) ∈ D → (p,0) ∈ e.source
  inverse : ∀ y ∈ D, ContDiffAt ℝ ∞ e.symm y
  smooth : ∀ y ∈ D, ContDiffAt ℝ ∞ e (e.symm y)
  exact_form : ∀ y ∈ D, f (e.symm y) = f (y.1,0) + form q y.2

namespace Joint
variable (c : Joint f)

def base := (fun p : P => (p,(0:E m))) ⁻¹' c.D

theorem base_open : IsOpen c.base :=
  c.opened.preimage (continuous_id.prodMk continuous_const)

theorem base_zero : (0 : P) ∈ c.base := c.center


def chart {p : P} (hp : p ∈ c.base) : Chart (slice f p) where
  q := c.q
  signs := c.signs
  e := (fiber c.e c.first p).symm
  D := Prod.mk p ⁻¹' c.D
  opened := c.opened.preimage (continuous_const.prodMk continuous_id)
  center := hp
  source _ hy := c.target hy
  origin := by
    have h : c.e.symm (p,0) = (p,0) := by
      simpa only [c.origin] using c.e.left_inv (c.zero_source p hp)
    exact congrArg Prod.snd h
  smooth x hx :=
    ((c.inverse (p,x) hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).snd
  inverse x hx := by
    have he := c.smooth (p,x) hx
    rw [← unpair_inv c.e c.first p (c.target hx)] at he
    exact (he.comp _ (contDiffAt_const.prodMk contDiffAt_id)).snd
  exact_form x hx := by
    change f (p,(c.e.symm (p,x)).2) = _
    rw [unpair_inv c.e c.first p (c.target hx)]
    exact c.exact_form _ hx

end Joint
end BerryTabor.Morse
