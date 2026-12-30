module

public import BerryTabor.UnityEnergy

@[expose] public section


/-!
# Local symbol formulas for a family of operators

The spatial domains and all cutoffs are fixed once. Each output symbol
is obtained by cutting the prescribed complete-symbol formula. All
existence witnesses are used only to prove the plane-wave identities.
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

variable {T : Type*} {A : Sources C B tube}

structure Quantization (A : Sources C B tube)
    (Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (h : T → X → ℝ) where
  self : ∀ t, ∀ᶠ r : ℝ in 𝓝[>] 0, IsSelfAdjoint (Q t r)
  dom : ∀ t i, (A.src i).domain (Q t)
  O : ι → Set (E d)
  opened : ∀ i, IsOpen (O i)
  contains : ∀ i (x : Cover D), projectBase x ∈ C.U i → C.q i x.val ∈ O i
  formula : ∀ i (ρ : Plane.Cut (E d)), tsupport ρ.val ⊆ O i → T → Plane.Spatial d
  realizes : ∀ i ρ hi t,
    ∃ Z : Plane.Complete (A.src i) (Q t) (h t) ρ (forwardOrder d + loss d),
      Z.B = formula i ρ hi t

namespace Quantization
variable {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {h : T → X → ℝ}
    (Z : Quantization A Q h)

def op (t : T) : Operator A (Q t) (h t) where
  self := Z.self t
  dom := Z.dom t
  O := Z.O
  opened := Z.opened
  contains := Z.contains
  complete i ρ hi := {
    B := Z.formula i ρ hi t
    leading := by
      obtain ⟨L,he⟩ := Z.realizes i ρ hi t
      rw [← he]
      exact L.leading
    symbol := by
      obtain ⟨L,he⟩ := Z.realizes i ρ hi t
      rw [← he]
      exact L.symbol }

variable (p : Panel c S)

theorem inside : Prod.fst '' p.target ⊆ Z.O p.site.chart.i := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hi := (p.support hx).1
  exact Z.contains _ ⟨x,p.site.inside hi⟩ (p.site.chart.piece.domain hi)

def grid : Grid p.target (Z.O p.site.chart.i) :=
  Grid.select p.target_compact (Z.opened _) (Z.inside p)

def spatial (t : T) : Plane.Spatial d :=
  Z.formula p.site.chart.i (Z.grid p).ρ (Z.grid p).supported t

def input : p.site.W.Column :=
  (p.amplitude.image ((Plane.bump (Z.grid p).ρ).smooth_cut (Z.grid p).χ (Z.grid p).τ)
    ((Plane.bump (Z.grid p).ρ).compact_cut (Z.grid p).χ (Z.grid p).τ)).choose

def output (t : T) : p.site.W.Column :=
  (p.amplitude.image ((Z.spatial p t).smooth_cut (Z.grid p).χ (Z.grid p).τ)
    ((Z.spatial p t).compact_cut (Z.grid p).χ (Z.grid p).τ)).choose

theorem a (t : T) : (p.rule (Z.op t)).a = (Z.grid p).input := rfl
theorem b (t : T) : (p.rule (Z.op t)).b = (Z.grid p).output (Z.spatial p t) := rfl
theorem input_eq (t : T) : p.cut (Z.op t) = Z.input p := rfl
theorem output_eq (t : T) : p.applied (Z.op t) = Z.output p t := rfl

theorem input_fixed (F : Selection C K O) (u v : T) :
    (F.patch (Z.op u)).inputMap = (F.patch (Z.op v)).inputMap := rfl

end Quantization
end BerryTabor.Canonical.Unity
