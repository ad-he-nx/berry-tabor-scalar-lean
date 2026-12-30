module

public import BerryTabor.RarePolarTransfer

@[expose] public section


/-!
# The scalar preliminary graph on one angle torus

A and PA are compactly localized maps out of the flat-angle L² space.
Their two Gram matrices are specified by scalar Fourier expansions.
Only the principal graph-composition rule and division by h are used
on the physical side. No inverse or square root is input.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular
open RapidModes (TestCut)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d k r : ℕ} {S O : Set (Space d)} {P : ℝ → Y →ₗ.[ℂ] Y} {H : Space d → ℝ}
    {g : OpenPrescription O r} {p : OpenPrescription O k}

structure Preliminary (P : ℝ → Y →ₗ.[ℂ] Y) (S : Set (Space d)) (H : Space d → ℝ)
    {O : Set (Space d)} (g : OpenPrescription O r) (p : OpenPrescription O k) where
  D : Set (Space d)
  opened : IsOpen D
  collar : S ⊆ D
  inside : D ⊆ O
  θ : Offset d
  A : Map (Angular.Physical d) Y
  L : Map (Angular.Physical d) Y
  graph : Graph P A L
  bounded : small 0 L
  gramSymbol : Amplitudes d
  energySymbol : Amplitudes d
  gramRegular : ∀ i < order d, Regular (gramSymbol i)
  energyRegular : ∀ i < order d, Regular (energySymbol i)
  gram : Matrices (order d) θ (pair A A) gramSymbol
  energy : Matrices (order d) θ (pair A L) energySymbol
  leading : ∀ x ∈ D, gramSymbol 0 x = 1
  gram_germ : ∀ x ∈ S, ∀ i < order d, gramSymbol i =ᶠ[𝓝 x] rawAmplitude g H 1 i
  energy_germ : ∀ x ∈ S, ∀ i < order d, energySymbol i =ᶠ[𝓝 x] rawAmplitude p H H i
  calculus : ∀ b : TestCut D, ∃ S ⊆ D, tsupport b.χ ⊆ S ∧
    ∃ C : GraphClass A (↥S × Angle d),
      after A (actionOperator θ b) ∈ C.ops ∧ after L (actionOperator θ b) ∈ C.ops

namespace Preliminary

variable (M : Preliminary P S H g p)

theorem unit : UnitOn (coefficients (order d) M.gramSymbol) M.D := by
  intro x hx
  have he : modes (fun _ : Space d => fun _ : Angle d => (1:ℝ)) = oneMode d :=
    mode_constant (fun _ => 1)
  rw [coefficients,truncate,ite_eq_left (show 0 < order d by unfold order; omega),← he]
  funext l
  simp only [modes_apply,M.leading x hx]
  rfl

theorem range (b : TestCut M.D) :
    Elliptic (order d) (fourier M.A) (fourier M.L) (b.A M.θ) := by
  obtain ⟨_,_,_,C,hb,hc⟩ := M.calculus b
  exact Elliptic.transfer (torusUnitary d)
    (C.elliptic (order d) (M.gram.bound M.gramRegular) M.bounded hb hc)

def chart : Chart P S (gramSeries (g.raw H)) (p.raw H) where
  D := M.D
  opened := M.opened
  collar := M.collar
  θ := M.θ
  A := fourier M.A
  L := fourier M.L
  graph := M.graph.fourier
  g := coefficients (order d) M.gramSymbol
  c := coefficients (order d) M.energySymbol
  gram := M.gram.rep M.gramRegular
  energy := M.energy.rep M.energyRegular
  principal := M.unit
  gram_germ x hx i hi := by
    rw [coefficients,truncate,ite_eq_left hi,← gram_modes]
    exact mode_germ (M.gram_germ x hx i hi)
  energy_germ x hx i hi := by
    rw [coefficients,truncate,ite_eq_left hi,← raw_modes]
    exact mode_germ (M.energy_germ x hx i hi)
  elliptic a := by
    obtain ⟨χ,hχ,hc,hin,hn⟩ := RapidModes.smooth_smaller a.compact
      (U := M.D) (fun _ hx => M.opened.mem_nhds (a.inside hx))
    exact ⟨⟨χ,hχ,hc,hin⟩,hn,M.range _⟩

end Preliminary
end BerryTabor.Polar
