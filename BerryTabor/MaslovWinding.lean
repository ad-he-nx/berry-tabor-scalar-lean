module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Maslov holonomy on the angle cover

For a continuous squared Lagrangian phase invariant under the deck group,
construct its lifted angle and the integer-valued index on the lattice.
We use the convention that a positive turn of the squared phase contributes
exp(-π i/2). The opposite convention follows by inversion.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Real

variable {X Λ : Type*} [TopologicalSpace X] [AddCommGroup Λ]

/-- Continuous action of angle translations, with no topology needed on the lattice. -/
structure Translations (Λ X : Type*) [AddCommGroup Λ] [TopologicalSpace X] where
  shift : Λ → X → X
  continuous : ∀ k, Continuous (shift k)
  zero : ∀ x, shift 0 x = x
  add : ∀ k l x, shift (k+l) x = shift k (shift l x)

/-- A full turn of the squared Lagrangian determinant contributes one
quarter turn with the negative sign to the transport. -/
def quarter (μ : Λ →+ ℤ) : AddChar Λ Circle where
  toFun k := Circle.exp (-(μ k : ℝ) * (2 * π) / 4)
  map_zero_eq_one' := by simp
  map_add_eq_mul' k l := by
    rw [map_add, Int.cast_add, ← Circle.exp_add]
    congr 1
    ring

theorem quarter_fourth (μ : Λ →+ ℤ) (k : Λ) : quarter μ k ^ 4 = 1 := by
  change Circle.exp _ ^ 4 = 1
  rw [← Circle.exp_natCast_mul]
  convert Circle.exp_int_mul_two_pi (-μ k) using 2
  push_cast
  ring

/-- The angular lift and all integer periods in the connected action family. -/
structure Lift (T : Translations Λ X) (g : X → Circle) where
  arg : X → ℝ
  continuous : Continuous arg
  projects : ∀ x, Circle.exp (arg x) = g x
  index : Λ →+ ℤ
  increment : ∀ k x, arg (T.shift k x) = arg x + (index k : ℝ) * (2 * π)

namespace Lift
variable {T : Translations Λ X} {g : X → Circle} (f : Lift T g)

def transport (x : X) := Circle.exp (-f.arg x / 4)

theorem transport_continuous : Continuous f.transport :=
  Circle.exp.continuous.comp (f.continuous.neg.div_const _)

theorem transport_fourth (x : X) : f.transport x ^ 4 = (g x)⁻¹ := by
  rw [transport, ← Circle.exp_natCast_mul, ← f.projects x, ← Circle.exp_neg]
  congr 1
  push_cast
  ring

theorem transport_shift (k : Λ) (x : X) :
    f.transport (T.shift k x) = f.transport x * quarter f.index k := by
  change Circle.exp (-f.arg (T.shift k x) / 4) =
    Circle.exp (-f.arg x / 4) * Circle.exp (-(f.index k : ℝ) * (2 * π) / 4)
  rw [f.increment, ← Circle.exp_add]
  congr 1
  ring

private theorem index_injective :
    Function.Injective (fun n : ℤ => (n : ℝ) * (2 * π)) := by
  intro m n h
  exact Int.cast_injective (mul_right_cancel₀ (by positivity : 2 * π ≠ 0) h)

/-- The index does not depend on the choice of branch of the lift. -/
theorem index_unique [ConnectedSpace X] (f' : Lift T g) : f.index = f'.index := by
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  have he : (fun y => f.arg y - f'.arg y) = fun _ => f.arg x - f'.arg x := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (f.continuous.sub f'.continuous)
      continuous_const _ x rfl
    ext1 y
    simp [Circle.exp_sub, f.projects, f'.projects]
  ext k
  apply index_injective
  have hu := congrFun he (T.shift k x)
  dsimp only at hu ⊢
  rw [f.increment, f'.increment] at hu
  linarith

end Lift

/-- The deck index is constructed, rather than supplied as a character.
Invariance need only hold after taking the squared determinant. -/
theorem has_lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (T : Translations Λ X) {g : X → Circle} (hg : Continuous g)
    (periodic : ∀ k x, g (T.shift k x) = g x) :
    Nonempty (Lift T g) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨a, ha⟩ := Circle.exp_surjective (g x)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨g, hg⟩ x a ha
  have hf (y : X) : Circle.exp (F y) = g y := congrFun hF y
  have h0 (k : Λ) : Circle.exp (F (T.shift k x)) = Circle.exp (F x) := by
    rw [hf, hf, periodic]
  choose m hm using fun k => Circle.exp_eq_exp.mp (h0 k)
  have he (k : Λ) (y : X) : F (T.shift k y) = F y + (m k : ℝ) * (2 * π) := by
    have hu : (F ∘ T.shift k) = fun z => F z + (m k : ℝ) * (2 * π) := by
      apply Circle.isCoveringMap_exp.eq_of_comp_eq
        (F.continuous.comp (T.continuous k)) (F.continuous.add continuous_const) _ x (hm k)
      ext1 z
      simp only [Function.comp_apply, Pi.add_apply, Circle.exp_add, hf, periodic,
        Circle.exp_int_mul_two_pi, mul_one]
    exact congrFun hu y
  have hz : m 0 = 0 := by
    apply Lift.index_injective
    have hu := he 0 x
    rw [T.zero] at hu
    simpa only [Int.cast_zero, zero_mul] using (add_left_cancel
      (hu.symm.trans (add_zero _).symm))
  have hadd (k l : Λ) : m (k+l) = m k + m l := by
    apply Lift.index_injective
    dsimp only
    rw [Int.cast_add, add_mul]
    have hu := he (k+l) x
    rw [T.add, he, he] at hu
    linarith
  exact ⟨⟨F, F.continuous, hf, ⟨⟨m, hz⟩, hadd⟩, he⟩⟩

end BerryTabor.Canonical.Maslov
