module

public import BerryTabor.ScalarMain

@[expose] public section


/-! # The space of all smooth invariant perturbations on the closed window -/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    (T : TorusCover μ W P ι)
open Rare.Box (Point)

def space : Submodule ℝ (X → ℝ) where
  carrier := {f | T.SmoothInvariant f ∧ tsupport f ⊆ closure W}
  zero_mem' := by
    refine ⟨⟨contMDiff_const,fun _ _ _ => rfl⟩,?_⟩
    simp
  add_mem' := by
    rintro f g ⟨⟨hf,hi⟩,hs⟩ ⟨⟨hg,hj⟩,ht⟩
    refine ⟨⟨hf.add hg,fun x y hxy => congrArg₂ (· + ·) (hi x y hxy) (hj x y hxy)⟩,?_⟩
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    by_cases h : f x = 0
    · exact ht (subset_tsupport _ (show g x ≠ 0 from fun e => hx (by simp [e,h])))
    exact hs (subset_tsupport _ h)
  smul_mem' := by
    rintro a f ⟨⟨hf,hi⟩,hs⟩
    refine ⟨⟨contMDiff_const.mul hf,fun x y hxy => congrArg (a * ·) (hi x y hxy)⟩,?_⟩
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    exact hs (subset_tsupport _ (show f x ≠ 0 from fun e => hx (by simp [e])))

def Variation := ↥T.space

namespace Variation
variable {T}

instance : AddCommGroup T.Variation := inferInstanceAs (AddCommGroup ↥T.space)
instance : Module ℝ T.Variation := inferInstanceAs (Module ℝ ↥T.space)

def val (v : T.Variation) : X → ℝ := (show ↥T.space from v).val

theorem mem (v : T.Variation) : T.SmoothInvariant v.val ∧ tsupport v.val ⊆ closure W :=
  (show ↥T.space from v).property

@[ext] theorem ext {u v : T.Variation} (he : u.val = v.val) : u = v :=
  Subtype.ext (p := fun f => f ∈ T.space) he

@[simp] theorem zero_val : (0 : T.Variation).val = 0 := rfl
@[simp] theorem add_val (u v : T.Variation) : (u+v).val = u.val+v.val := rfl
@[simp] theorem smul_val (a : ℝ) (v : T.Variation) : (a • v).val = a • v.val := rfl

theorem add_invariant {f : X → ℝ} (hf : T.SmoothInvariant f) (v : T.Variation) :
    T.SmoothInvariant (f + v.val) := by
  refine ⟨hf.1.add v.mem.1.1,fun x y hxy => ?_⟩
  exact congrArg₂ (· + ·) (hf.2 x y hxy) (v.mem.1.2 x y hxy)

end Variation
end BerryTabor.Canonical.Unity.TorusCover
