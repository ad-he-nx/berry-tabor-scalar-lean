module

public import BerryTabor.UnityRule

@[expose] public section


/-!
# Choosing the angular atlas once

The open domain of the normalized symbol has compact closure in the
original action chart. All amplitudes extend on that larger chart.
No Hamiltonian, quantization or spectral cutoff enters this choice.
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

structure Selection (C : Configurations D ι) (K O : Set (E d)) where
  choice : C.Choice
  primitive : C.Primitive
  V : Set (E d)
  opened : IsOpen V
  collar : K ⊆ V
  inside : V ⊆ O
  small : closure V ⊆ D
  compact : IsCompact (closure V)
  n : ℕ
  parts : Fin n → Panel choice primitive
  angular : ∀ x ∈ closure V, ∀ t, (∑ i, (parts i).weight.value (t,x)) = 1

theorem select (C : Configurations D ι) (hc : Convex ℝ D)
    (x₀ J₀ : E d) (h₀ : J₀ ∈ D)
    (hz : ∀ i, cycleIntegral C.form x₀ J₀ (Pi.basisFun ℤ (Fin d) i) = 0)
    (hK : IsCompact K) (hk : K ⊆ D) (ho : D ⊆ O) : Nonempty (Selection C K O) := by
  obtain ⟨c⟩ := C.calibrate hc ⟨J₀,h₀⟩
  obtain ⟨S⟩ := C.primitive hc x₀ J₀ h₀ hz
  obtain ⟨V,hV,hKV,hVD,hcV⟩ := exists_open_between_and_isCompact_closure hK C.opened hk
  obtain ⟨n,f,hf⟩ := Panel.partition c S hcV hVD
  exact ⟨⟨c,S,V,hV,hKV,subset_closure.trans (hVD.trans ho),hVD,hcV,n,f,hf⟩⟩

namespace Selection
variable (F : Selection C K O) {A : Sources C B tube} (L : Operator A P H)

theorem sub : F.V ⊆ D := subset_closure.trans F.small

theorem one {x : E d} (hx : x ∈ F.V) (t : Angle d) :
    (∑ i, (F.parts i).angular (t,x)) = 1 := by
  simp only [Panel.angular,← Complex.ofReal_sum,F.angular _ (subset_closure hx),Complex.ofReal_one]

def atom (i : Fin F.n) : Atom B P F.V tube where
  U := ((F.parts i).atom L).U
  move := ((F.parts i).atom L).move
  dom := ((F.parts i).atom L).dom
  q := ((F.parts i).atom L).q
  p := ((F.parts i).atom L).p
  r := ((F.parts i).atom L).r
  t := ((F.parts i).atom L).t
  G := ((F.parts i).atom L).G
  W := ((F.parts i).atom L).W
  C := ((F.parts i).atom L).C
  geometric X hx hc := ((F.parts i).atom L).geometric X (hx.trans F.sub) hc

def patch : Polar.ProductPatch B P K O tube where
  D := F.V
  opened := F.opened
  collar := F.collar
  inside := F.inside
  θ := F.choice.offset
  count := F.n
  atoms := F.atom L
  localRule i := (F.parts i).rule L
  geometry := A.geometry L.dom F.parts

def input (i : Fin F.n) := (F.parts i).site.map (A.src (F.parts i).site.chart.i) ((F.parts i).cut L)
def output (i : Fin F.n) :=
  (F.parts i).site.map (A.src (F.parts i).site.chart.i) ((F.parts i).applied L)

theorem input_eq : (F.patch L).inputMap = ∑ i, F.input L i := rfl
theorem output_eq : (F.patch L).modelMap = ∑ i, F.output L i := rfl

end Selection
end BerryTabor.Canonical.Unity
