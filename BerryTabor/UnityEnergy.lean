module

public import BerryTabor.UnityGram

@[expose] public section


/-!
# Principal energy and normalized physical columns

The only connection required between the physical symbol and its
action expression is constancy along each action leaf.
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
open Polar (forwardOrder loss)

variable {A : Sources C B tube} (L : Operator A P H) {e : E d → ℝ}
    (hH : ∀ x ∈ D, ∀ z ∈ tube {x}, H z = e x)

namespace Panel
variable (p : Panel c S)

def energyProfile (e : E d → ℝ) (x : Angle d × E d) := (e x.2:ℂ) * p.angular x

include hH in
theorem applied_profile : p.site.Profile (p.applied L) (p.energyProfile e) := by
  constructor
  · intro x hx
    let y : Cover D := ⟨x,p.site.inside hx⟩
    have hu := A.represents _ y (p.site.chart.piece.domain hx)
    have ht := A.tubes y {x.2} (singleton_subset_iff.mpr y.property.2) isCompact_singleton rfl
    have he : H ((A.src p.site.chart.i).physical (p.physical x)) = e x.2 := by
      change H ((A.src p.site.chart.i).physical
        (C.q p.site.chart.i y.val,C.p p.site.chart.i y.val)) = _
      rw [hu,hH x.2 y.property.2 _ ht]
    rw [p.applied_graph L x,he,(p.cut_profile L).graph _ hx,mul_left_comm]
    rfl
  · intro x hx hn
    exact (p.cut_profile L).active x hx (right_ne_zero_of_mul hn)

end Panel

namespace Selection
variable (F : Selection C K O)

include hH in
theorem principal : (F.patch L).principal e := by
  intro x hx i
  let T := (F.patch L).atoms i
  change T.OnLeaf ((F.patch L).localRule i) x (e x)
  intro y hy _
  have hs : {x} ⊆ (F.patch L).D := singleton_subset_iff.mpr hx
  have hm := T.geometric {x} hs isCompact_singleton (y,x) hy (mem_singleton x)
  have he := ((F.parts i).implements L).1 (T.q (T.G.z (y,x)),T.p (T.G.z (y,x)))
  change ((F.patch L).localRule i).b _ =
    (H (T.U.physical _) : ℂ) * _ at he
  rw [hH x (F.sub hx) _ hm] at he
  exact he

include hH in
theorem leading : (F.patch L).physical.LeadingSamples e :=
  (F.patch L).leading (F.principal L hH) (F.normalized L)

include hH in
theorem energy :
    ∀ x ∈ (F.patch L).D, (F.patch L).physical.energy.symbol 0 () x =
      modes (fun y _ => e y) () x :=
  fun _ hx => ((F.patch L).physical.leading_of_samples (F.leading L hH) hx).2

include hH in
theorem energy_expansion :
    Nonempty (Expansion (F.patch L).θ (F.patch L).D
      (tested (F.patch L).inputMap (F.patch L).modelMap) (fun x => (e x.2:ℂ))) := by
  have hp (i j : Fin F.n) :
      Nonempty (Expansion F.choice.offset D (tested (F.input L i) (F.output L j))
        (fun x => conj ((F.parts i).angular x) * (F.parts j).energyProfile e x)) :=
    (A.channel _ _).expansion ((F.parts i).cut_profile L) ((F.parts j).applied_profile L hH)
  obtain ⟨E⟩ := Expansion.tested_sum (g := fun i => (F.parts i).angular)
    (h := fun i => (F.parts i).energyProfile e) hp
  refine ⟨E.change F.sub (fun _ _ _ _ => rfl) ?_⟩
  intro x hx t
  simp only [Panel.energyProfile,← Finset.mul_sum,F.one hx t,map_one,one_mul,mul_one]

end Selection
end BerryTabor.Canonical.Unity
