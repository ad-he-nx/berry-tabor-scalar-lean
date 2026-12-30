module

public import BerryTabor.UnitySelection

@[expose] public section


/-!
# The angular partition of the Gram matrix

This constructs the readings, proves their partition identity, and
deduces orthogonality of actual moving columns. Neither an operator
norm estimate nor a spanning hypothesis is used for normalization.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
open Transport.Integral
open scoped RealInnerProductSpace

variable {L R : Site c S}
open MeasureTheory UnitAddTorus Angular
variable {M X : Type} [MeasurableSpace M] {m : Measure M}
    {U V : Source m d X}
variable {J : Type} [Fintype J] {B : Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {tube : Set (E d) → Set X}
    {H : X → ℝ} {K O : Set (E d)}
open Polar (forwardOrder loss oneMode mode_constant)
namespace Selection
variable (F : Selection C K O) {A : Sources C B tube} (L : Operator A P H)

theorem gram_expansion :
    Nonempty (Expansion (F.patch L).θ (F.patch L).D
      (tested (F.patch L).inputMap (F.patch L).inputMap) 1) := by
  have hp (i j : Fin F.n) :
      Nonempty (Expansion F.choice.offset D (tested (F.input L i) (F.input L j))
        (fun x => conj ((F.parts i).angular x) * (F.parts j).angular x)) :=
    (A.channel _ _).expansion ((F.parts i).cut_profile L) ((F.parts j).cut_profile L)
  obtain ⟨E⟩ := Expansion.tested_sum (g := fun i => (F.parts i).angular)
    (h := fun i => (F.parts i).angular) hp
  refine ⟨E.change F.sub (fun _ _ _ _ => rfl) ?_⟩
  intro x hx t
  rw [F.one hx t,map_one,one_mul]
  rfl

theorem readings : ∃ R : (F.patch L).Readings, R.partition :=
  Expansion.readings (F.patch L) (F.gram_expansion L).some

def reading := (F.readings L).choose
theorem partition : (F.reading L).partition := (F.readings L).choose_spec

theorem gram :
    ∀ x ∈ (F.patch L).D, (F.patch L).physical.gram.symbol 0 () x =
      modes (1 : E d → Angle d → ℝ) () x :=
  (F.reading L).unit (F.partition L)

theorem normalized : (F.patch L).normalized := by
  intro x hx
  obtain ⟨n,hn⟩ := mid_tendsto (F.patch L).θ (0 : lattice d) () x
  refine ⟨n,hn,fun k => ?_⟩
  have ht := Polar.leading_pair_limit (F.patch L).physical.gram_expansion
    (by unfold forwardOrder Symbol.order; omega) (x := x) (n := n) hn k
  have he : modes (1 : E d → Angle d → ℝ) = oneMode d := mode_constant (fun _ => 1)
  rw [F.gram L x hx,he] at ht
  by_cases hk : k = 0
  · simpa [hk,oneMode,Symbol.principal] using ht
  have hv : (k : E d) ≠ 0 := fun h => hk (Subtype.ext h)
  simpa [hk,hv,oneMode,Symbol.principal] using ht

end Selection
end BerryTabor.Canonical.Unity
