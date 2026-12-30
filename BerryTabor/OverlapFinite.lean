module

public import BerryTabor.OverlapSplit
public import BerryTabor.UniformJet

@[expose] public section


/-! # Finite sums with unrelated phase covers -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary Toroidal
open Rare.Box (Label)
open scoped ContDiff
variable {d n N : ℕ} {θ : Offset d} {X : ℝ → Label d → Label d → ℂ}

def Decomposition (N : ℕ) (θ : Offset d) (X : ℝ → Label d → Label d → ℂ) (f : Fin n → Term d) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
    ‖X h z w - ∑ i, (f i).U.contribution (f i).A h
      (Polar.actionPoint θ h (z+w)) (Polar.actionPoint θ h z)‖ ≤ C*h^(N+Polar.loss d)

namespace Integral

structure Localized (θ : Offset d) where
  φ : Arena d → ℝ
  a : Arena d → ℂ
  smooth : ContDiff ℝ ∞ φ
  regular : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  covered : Covered θ φ a

def Localized.read (A : Localized θ) := matrix θ A.φ A.a

structure Model (N : ℕ) (θ : Offset d) (X : ℝ → Label d → Label d → ℂ) where
  size : ℕ
  parts : Fin size → Localized θ
  error : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
    ‖X h z w - ∑ i, (parts i).read h z w‖ ≤ C*h^(N+Polar.loss d)

theorem Model.decompose (M : Model N θ X) :
    ∃ (n : ℕ) (f : Fin n → Term d), Decomposition N θ X f := by
  classical
  let k := N+Polar.loss d
  choose n f hf using fun i =>
    (M.parts i).covered.split (M.parts i).smooth (M.parts i).regular (M.parts i).compact
  choose C hC hc using fun i => hf i k
  let S := (i : Fin M.size) × Fin (n i)
  let e := Fintype.equivFin S
  let g (x : S) := f x.1 x.2
  obtain ⟨B,hB,hb⟩ := M.error
  refine ⟨_,g ∘ e.symm,B + ∑ i, C i, add_nonneg hB
    (Finset.sum_nonneg fun i _ => hC i),?_⟩
  filter_upwards [hb,eventually_all.mpr hc] with h hh hu z w
  let I := Polar.actionPoint θ h (z+w)
  let J := Polar.actionPoint θ h z
  let val (t : Term d) := t.U.contribution t.A h I J
  have he : ∑ l, val ((g ∘ e.symm) l) = ∑ i, ∑ j, val (f i j) := by
    rw [← e.sum_comp]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact Fintype.sum_sigma (fun x : S => val (g x))
  change ‖X h z w - ∑ l, val ((g ∘ e.symm) l)‖ ≤ (B+∑ i, C i)*h^k
  rw [he,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hh z w) ?_)
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hu i z w)

end Integral
end BerryTabor.Canonical.Transport
