module

public import BerryTabor.FrameBridgePolar
public import BerryTabor.RarePolarUpper
public import BerryTabor.RareNonstationaryKernel

@[expose] public section


/-!
# Scalar chart construction from the forward diagonal test

This variant uses no choice of reverse graph frame or phase module.
Each chart still requires both lower-symbol prescriptions, the physical
graph, the three matrix estimates, and the forward diagonal bound.
-/
open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor

open IntegralActions Toroidal
open RapidModes (Patch TestCut)

variable {b n d k r : ℕ} {ι : Type*} [Nonempty ι] {X Y : Type}
    [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

namespace Polar
open Symbol Angular

structure DiagonalChart (P : ℝ → Y →ₗ.[ℂ] Y) (S : Set (Space d)) (H : Space d → ℝ)
    {O : Set (Space d)} (g : OpenPrescription O r) (p : OpenPrescription O k) where
  D : Set (Space d)
  opened : IsOpen D
  collar : S ⊆ D
  inside : D ⊆ O
  θ : Offset d
  A : Map (Angular.Physical d) Y
  L : Map (Angular.Physical d) Y
  graph : Graph P A L
  squareSymbol : Amplitudes d
  squareRegular : Regular (squareSymbol 0)
  square : Matrices 1 θ (pair L L) squareSymbol
  gramSymbol : Amplitudes d
  energySymbol : Amplitudes d
  gramRegular : ∀ i < order d, Regular (gramSymbol i)
  energyRegular : ∀ i < order d, Regular (energySymbol i)
  gram : Matrices (order d) θ (pair A A) gramSymbol
  energy : Matrices (order d) θ (pair A L) energySymbol
  leading : ∀ x ∈ D, gramSymbol 0 x = 1
  gram_germ : ∀ x ∈ S, ∀ i < order d, gramSymbol i =ᶠ[𝓝 x] rawAmplitude g H 1 i
  energy_germ : ∀ x ∈ S, ∀ i < order d, energySymbol i =ᶠ[𝓝 x] rawAmplitude p H H i

  frame : DiagonalTest (order d) D θ A L

namespace DiagonalChart

variable {S O : Set (Space d)} {P : ℝ → Y →ₗ.[ℂ] Y} {H : Space d → ℝ}
    {g : OpenPrescription O r} {p : OpenPrescription O k} (M : DiagonalChart P S H g p)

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
  exact M.frame.elliptic (M.gram.bound M.gramRegular) (M.square.bound (by
    intro i hi
    rw [show i = 0 by omega]
    exact M.squareRegular))
    (M.gram.rep M.gramRegular) M.unit (M.energy.rep M.energyRegular) b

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

end DiagonalChart
end Polar

namespace Foliation

variable (A : Foliation μ W ι b (n+2)) {k r : ι → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

structure DiagonalKernels (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) (a c : ℝ) where
  chart : ∀ e : Patch (A.chartDomain u a c), Polar.DiagonalChart P e.K
    (A.chartAction u e.chart ∘ coord _) (g e.chart) (p e.chart)
  interaction : ∀ e f : Patch (A.chartDomain u a c), e.chart ≠ f.chart →
    ∀ S ⊆ (chart e).D, IsCompact S → ∀ R ⊆ (chart f).D, IsCompact R →
      Disjoint (A.fullTube e.chart S) (A.fullTube f.chart R) →
      Nonstationary.Overlap (chart e).θ (chart f).θ (chart e).A (chart f).A S R
        (A.fullTube e.chart S) (A.fullTube f.chart R)

def diagonalCharts {u : A.atlas.fixed} {P : ℝ → Y →ₗ.[ℂ] Y} {a c : ℝ}
    (M : A.DiagonalKernels g p u P a c) : A.PolarQuantization g p u P a c where
  chart e := (M.chart e).chart
  separated e f h x y hd := by
    obtain ⟨x',y',hx,hy,hd⟩ := A.tube_enlarge x y (M.chart e).opened (M.chart f).opened
      (M.chart e).inside (M.chart f).inside hd
    exact ⟨x',y',hx,hy,(M.interaction e f h _ x'.inside x'.compact _ y'.inside y'.compact hd).separated hd |>.overlap x' y'⟩

end Foliation
end BerryTabor
