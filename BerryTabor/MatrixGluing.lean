module

public import BerryTabor.RarePhaseLaw

@[expose] public section


/-! # Global reduction using the three Fourier matrix estimates

This form accepts the output type of the local transfer theorem after
gluing, including any summably small errors on the assembled chart.
It still needs the frame tests and the fixed local symbol rules.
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

structure MatrixChart (P : ℝ → Y →ₗ.[ℂ] Y) (S : Set (Space d)) (H : Space d → ℝ)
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

  frame : PhaseShift.Frame D θ A L

namespace MatrixChart

variable {S O : Set (Space d)} {P : ℝ → Y →ₗ.[ℂ] Y} {H : Space d → ℝ}
    {g : OpenPrescription O r} {p : OpenPrescription O k} (M : MatrixChart P S H g p)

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
  obtain ⟨R,hR⟩ := M.frame.kernels M.opened (M.gram.bound M.gramRegular) b
  exact R.elliptic (M.gram.bound M.gramRegular) (M.square.bound (by
    intro i hi
    rw [show i = 0 by omega]
    exact M.squareRegular))
    (by unfold order; omega) (M.gram.rep M.gramRegular) M.unit M.opened b hR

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

end MatrixChart
end Polar

namespace Foliation

variable (A : Foliation μ W ι b (n+2)) {k r : ι → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

structure MatrixKernels (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) (a c : ℝ) where
  chart : ∀ e : Patch (A.chartDomain u a c), Polar.MatrixChart P e.K
    (A.chartAction u e.chart ∘ coord _) (g e.chart) (p e.chart)
  interaction : ∀ e f : Patch (A.chartDomain u a c), e.chart ≠ f.chart →
    ∀ S ⊆ (chart e).D, IsCompact S → ∀ R ⊆ (chart f).D, IsCompact R →
      Disjoint (A.fullTube e.chart S) (A.fullTube f.chart R) →
      Nonstationary.Overlap (chart e).θ (chart f).θ (chart e).A (chart f).A S R
        (A.fullTube e.chart S) (A.fullTube f.chart R)

def matrixCharts {u : A.atlas.fixed} {P : ℝ → Y →ₗ.[ℂ] Y} {a c : ℝ}
    (M : A.MatrixKernels g p u P a c) : A.PolarQuantization g p u P a c where
  chart e := (M.chart e).chart
  separated e f h x y hd := by
    obtain ⟨x',y',hx,hy,hd⟩ := A.tube_enlarge x y (M.chart e).opened (M.chart f).opened
      (M.chart e).inside (M.chart f).inside hd
    exact ⟨x',y',hx,hy,(M.interaction e f h _ x'.inside x'.compact _ y'.inside y'.compact hd).separated hd |>.overlap x' y'⟩

structure MatrixInputs (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) : Prop where
  graph : ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (P h)
  count : ∀ a c (V : PhaseWindow μ (A.atlas.energy u) a c),
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → V.band.ν ≪ volume →
      UpperWeyl (n+2) (bands P a c) V.band.mass
  charts : ∀ a c, PhaseWindow μ (A.atlas.energy u) a c →
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.MatrixKernels g p u P a c)

theorem matrix_poisson (Y : Type) [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] :
    Prevalent A.atlas.shift (fun u => A.atlas.atlas.regular u ∧
      ∀ P : ℝ → Y →ₗ.[ℂ] Y, A.MatrixInputs g p u P →
        (∀ a c : ℝ, ∃ Z : ℝ → Spectrum,
          ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a c) (Z h)) ∧
        A.Law u P ∧ AllOrigins μ (A.atlas.energy u) W P (n+2)) := by
  let G := A.atlas.atlas
  let r := A.polarRecipe g p
  obtain ⟨D,hD,hp,hk⟩ := G.prepared A.atlas.shift_continuous
    (fun q j => RapidModes.rule (RapidModes.physicalRecipe r j) q)
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro P ht
  have hd := DiscreteFamily.of_graph ht.graph
  suffices hh : A.Law u P from
    ⟨fun a c => ⟨_,hd.read a c⟩,hh,all_origins (by omega) hh⟩
  intro a c V hw
  have hj := V.projects A.partition hw (fun i => (G.smooth u i).continuous.measurable)
    (A.atlas.energy_action u)
  have ha := hj.ac (G.smooth u) (G.nonzero u (hp u hu).1)
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, (bands P a c h).J = Icc a c :=
    .of_forall fun _ => physicalBand_interval _ _ _
  have hcount : UpperWeyl (n+2) (bands P a c) V.band.mass :=
    ht.count a c V hw ha
  have hm := A.polar_microlocal g p (V := V.band)
    (ht.graph.mono fun _ h => h.selfAdjoint) ⟨A.matrixCharts g p (ht.charts a c V hw).some⟩
  have h := G.upper_conclusion r u V.band (bands P a c) (hp u hu).1
    (hp u hu).2 hj hb hcount (hm.operators.localComparison hd)
  exact ⟨ha,fun Z hz => V.absolute_poisson_of_multiplicity ha hb h (hd.multiplicity hz)⟩

end BerryTabor.Foliation
