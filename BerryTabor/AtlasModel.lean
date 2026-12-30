module

public import BerryTabor.SelectionInstance
public import BerryTabor.Microlocal
public import BerryTabor.ConcentrationPanelTests

@[expose] public section


/-! # The chart quantization input and the actual law of the corrected grid -/
noncomputable section
namespace BerryTabor.Selection
open MeasureTheory Set Probe Filter Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord)

variable {n : ℕ} {V : PhaseBand} {O : ℕ → Set (Point (n+2))} {f : ℕ → Point (n+2) → ℝ}
    {B : Selection V O f} (G : B.Geometry)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hp : V.Projects O f)
    (hne : ∀ j, ∀ᵐ x ∂volume.restrict (O j), partial₀ (f j) x ≠ 0)
    (R : ℚ → ℕ → Jet.Rule (n+2)) (S : ℝ → SpectralBand)

/-- An operator model for one disjoint finite chart family. The final field
is locality of the scalar zero modes computed by the finite recursion. -/
structure Realization where
  θ : ℝ → Fin B.m → Space (n+2)
  F : Type
  [normed : NormedAddCommGroup F]
  [ip : InnerProductSpace ℂ F]
  [complete : CompleteSpace F]
  [nontrivial : Nontrivial F]
  M : Symbol.Model (G.model hf hp hne θ) F
  egorov : Symbol.Egorov M S
  local_rule : ∀ q : ℚ, ∀ hq : (0:ℝ) < q,
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i : Fin B.m, ∀ x ∈ G.charts.region i,
      (M.effective hq).H h i x = (R q (B.κ i)).symbol (f (B.κ i)) h (coord _ x)

attribute [instance] Realization.normed Realization.ip Realization.complete Realization.nontrivial

namespace Realization
variable {G hf hp hne R S} (Z : Realization G hf hp hne R S)
    {q : ℚ} (hq : (0:ℝ) < q)

def boxes : (Z.M.effective hq).BoxCoordinates B.F B.L where
  j := Equiv.refl _
  e := coord _
  lattice := IntegralActions.member
  region k x := Set.ext_iff.mp (G.region k) x

def tested (B : Selection V O f) (R : ℕ → Jet.Rule (n+2)) (t : ℝ) (i : Fin B.m) :=
  (R (B.κ i)).symbol (f (B.κ i)) (t*B.L) ∘ (B.F i).chart B.L

lemma zero (i : Fin B.m) : tested B (R q) 0 i = B.action i := by
  simp only [tested,zero_mul,Jet.Rule.symbol_zero,action]

lemma agree : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, EqOn (tested B (R q) (h/B.L) i)
    ((Z.boxes hq).normalized (h/B.L) i) (core 0 1) := by
  filter_upwards [Z.local_rule q hq] with h hh
  intro i x hx
  let y := (B.F i).chart B.L x
  have hy : (coord _).symm y ∈ G.charts.region i := by
    rw [G.region,mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
    exact (B.F i).chart_inside B.length_pos hx
  change (R q (B.κ i)).symbol (f (B.κ i)) (h/B.L*B.L) y =
    (Z.M.effective hq).H (h/B.L*B.L) i ((coord _).symm y)
  rw [div_mul_cancel₀ _ B.length_pos.ne',hh i _ hy,ContinuousLinearEquiv.apply_symm_apply]

theorem rational (ht : Batch.Moving.Simultaneous (tested B (R q))) :
    RationalLaw (n+2) (Z.M.effective hq).grid B.density := by
  have hi (i) : Cube.Increasing (tested B (R q) 0 i) := by
    rw [zero]; exact B.increasing hf i
  have h := (Z.boxes hq).of_normalized B.length_pos (ht hi) (Z.agree hq)
  simp_rw [zero] at h
  exact h

end Realization
end BerryTabor.Selection
