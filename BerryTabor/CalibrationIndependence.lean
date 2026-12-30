module

public import BerryTabor.CalibrationLift

@[expose] public section


/-! # The angular index is independent of the partition of unity -/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Windows
open Set Filter Topology Real Maslov

variable {X Y J Λ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup Λ]
    {T : Translations Λ X} (W : Windows T Y J)
    {ρ ψ : PartitionOfUnity J Y univ} (hρ : ρ.IsSubordinate W.U) (hψ : ψ.IsSubordinate W.U)

include hρ hψ in
theorem change_continuous : Continuous (fun x => W.average ψ x - W.average ρ x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := W.cover (W.base x)
  apply (W.difference_continuous ψ hψ hi |>.sub (W.difference_continuous ρ hρ hi)).congr_of_eventuallyEq
  exact Eventually.of_forall (fun _ => by simp)

def moveLift (f : Lift T (W.gauss ρ)) (hρ : ρ.IsSubordinate W.U)
    (hψ : ψ.IsSubordinate W.U) : Lift T (W.gauss ψ) where
  arg x := f.arg x + π * (W.average ψ x - W.average ρ x)
  continuous := f.continuous.add (continuous_const.mul (W.change_continuous hρ hψ))
  projects x := by
    obtain ⟨i,hi⟩ := W.cover (W.base x)
    rw [Circle.exp_add,f.projects,W.local_eq ρ hi,W.local_eq ψ hi,← Circle.exp_add]
    congr 1
    ring
  index := f.index
  increment k x := by
    rw [f.increment,W.average_shift ρ hρ,W.average_shift ψ hψ]
    ring

include hρ hψ in
theorem index_unique [ConnectedSpace X] (f : Lift T (W.gauss ρ)) (g : Lift T (W.gauss ψ)) :
    f.index = g.index :=
  (W.moveLift f hρ hψ).index_unique g

theorem move_factor (f : Lift T (W.gauss ρ)) (hρ : ρ.IsSubordinate W.U)
    (hψ : ψ.IsSubordinate W.U) (i : J) (x : X) :
    W.factor ψ (W.moveLift f hρ hψ) i x = W.factor ρ f i x := by
  simp only [factor,mismatch,moveLift]
  congr 1
  ring

end BerryTabor.Canonical.Calibration.Windows
