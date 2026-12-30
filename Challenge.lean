module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Scalar Berry–Tabor statistics

A smooth cotangent model exists for every measured configuration atlas.
The limit theorem applies to every such model. The law of perturbations in
a prescribed neighborhood is chosen before the background Hamiltonian.
The symbol rule is fixed. Realizations, bands and eigenvalue enumerations
are quantified after the perturbation.
-/

@[expose] public section
noncomputable section
namespace BerryTabor
open Set Filter Topology MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ## Coordinates and normalized phase volume -/

namespace Stationary
/-- Euclidean space of dimension m. -/
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
/-- Complex Schwartz functions in m variables. -/
abbrev Amp (m : ℕ) := SchwartzMap (E m) ℂ
end Stationary
open Stationary

namespace Rare.Box
/-- Real coordinates indexed by a finite set. -/
abbrev Point (d : ℕ) := Fin d → ℝ
end Rare.Box
open Rare.Box (Point)

namespace IntegralActions
/-- Euclidean model space for manifold charts. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Read Euclidean vectors in the standard basis. -/
abbrev coord (d : ℕ) : Space d ≃L[ℝ] Point d :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
end IntegralActions
open IntegralActions

namespace Toroidal
variable {T : Type}
/-- Nonnegative square of a real amplitude. -/
def ampSquare (w : T → ℝ) (t : T) : ℝ≥0 := ⟨(w t)^2,sq_nonneg _⟩
namespace Angular
/-- The torus of angles with period one in each coordinate. -/
abbrev Angle (d : ℕ) := UnitAddTorus (Fin d)
variable {d : ℕ}
/-- Reduction modulo the integer lattice. -/
def project (y : Point d) : Angle d := fun i => (y i : UnitAddCircle)
end Angular
end Toroidal
open Toroidal

namespace Canonical
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Transport
/-- Pullback of a covector by the derivative, using the Euclidean duality. -/
def covector [CompleteSpace V] (f : V → V) (x ξ : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    (((InnerProductSpace.toDual ℝ V) ξ).comp (fderiv ℝ f x))
end Transport
/-- Preservation of the canonical alternating form by a pair of derivatives. -/
def Symplectic (A B : V × V →L[ℝ] V) :=
  ∀ v w, ⟪A v,B w⟫ - ⟪B v,A w⟫ =
    ⟪v.1,w.2⟫ - ⟪v.2,w.1⟫
/-- Smoothness and the symplectic identity at a point. -/
def CanonicalAt (q p : V × V → V) (x : V × V) :=
  ContDiffAt ℝ ∞ q x ∧ ContDiffAt ℝ ∞ p x ∧ Symplectic (fderiv ℝ q x) (fderiv ℝ p x)
end
open Transport

namespace Maslov
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
/-- Angle cover before reduction modulo integers, with action domain D. -/
abbrev Cover (D : Set V) := ↥((univ : Set V) ×ˢ D)
end Maslov
open Maslov

namespace Calibration
variable {d : ℕ} {D : Set (E d)}
/-- Angle torus times the action domain. -/
abbrev Base (D : Set (E d)) := ↥((univ : Set (Angular.Angle d)) ×ˢ D)
/-- Quotient the angle coordinate and keep the action. -/
def projectBase (x : Cover D) : Base D :=
  ⟨(Angular.project (coord d x.val.1),x.val.2),mem_univ _,x.property.2⟩
end Calibration
open Calibration

namespace Unity
section
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
/-- Position chart with a smooth positive square root w of the density. -/
structure VolumeChart (m : Measure M) (d : ℕ) [ChartedSpace (E d) M] where
  e : OpenPartialHomeomorph M (E d)
  measurable : Measurable e
  inverse_measurable : Measurable e.symm
  smooth : ∀ u ∈ e.source, ContMDiffAt 𝓘(ℝ,E d) 𝓘(ℝ,E d) ∞ e u
  back : ∀ x ∈ e.target, ContMDiffAt 𝓘(ℝ,E d) 𝓘(ℝ,E d) ∞ e.symm x
  w : E d → ℝ
  regular : ∀ x ∈ e.target, ContDiffAt ℝ ∞ w x
  positive : ∀ x ∈ e.target, 0 < w x
  outside : ∀ x ∉ e.target, w x = 0
  b_measurable : Measurable w
  density : (m.restrict e.source).map e =
    volume.withDensity fun x => (ampSquare w x : ℝ≥0∞)
/-- Position charts covering the configuration manifold. -/
structure PositionAtlas (m : Measure M) (d : ℕ) [ChartedSpace (E d) M] (I : Type) where
  chart : I → VolumeChart m d
  cover : ∀ u, ∃ i, u ∈ (chart i).e.source
namespace VolumeChart
variable (A B : VolumeChart m d)
/-- Forward change of position coordinates. -/
def into : OpenPartialHomeomorph (E d) (E d) := A.e.symm.trans B.e
/-- Reciprocal half-density in the chart, extended by zero. -/
def wInv : M → ℝ := A.e.source.indicator (fun u => (A.w (A.e u))⁻¹)
end VolumeChart

/-- Cotangent coordinates with the dual derivative transition law. -/
structure CotangentAtlas (m : Measure M) (d : ℕ) [ChartedSpace (E d) M]
    (X I : Type) where
  chart : I → VolumeChart m d
  cover : ∀ u, ∃ i, u ∈ (chart i).e.source
  project : X → M
  physical : I → E d × E d → X
  momentum : I → X → E d
  base : ∀ i x, x ∈ (chart i).e.target → ∀ ξ,
    project (physical i (x,ξ)) = (chart i).e.symm x
  mom : ∀ i x, x ∈ (chart i).e.target → ∀ ξ,
    momentum i (physical i (x,ξ)) = ξ
  inverse : ∀ i z, project z ∈ (chart i).e.source →
    physical i ((chart i).e (project z), momentum i z) = z
  covariant : ∀ i j x, x ∈ ((chart i).into (chart j)).source → ∀ ξ,
    physical i (x,covector ((chart i).into (chart j)) x ξ) =
      physical j ((chart i).into (chart j) x,ξ)

namespace CotangentAtlas
variable (P : CotangentAtlas m d X I)
/-- Phase points projecting into a position chart. -/
def domain (i : I) := P.project ⁻¹' (P.chart i).e.source
/-- All momenta over the position chart's target. -/
def product (i : I) := (P.chart i).e.target ×ˢ (univ : Set (E d))
/-- Read position and momentum in the specified chart. -/
def read (i : I) (x : X) := ((P.chart i).e (P.project x),P.momentum i x)
variable [TopologicalSpace X]
/-- The projection is continuous and both directions of each chart are smooth. -/
structure Smooth (P : CotangentAtlas m d X I) (b : ℕ) [ChartedSpace (Space b) X] : Prop where
  continuous : Continuous P.project
  forward : ∀ i, ContMDiffOn 𝓘(ℝ,Space b) 𝓘(ℝ,E d × E d) ∞ (P.read i) (P.domain i)
  back : ∀ i, ContMDiffOn 𝓘(ℝ,E d × E d) 𝓘(ℝ,Space b) ∞ (P.physical i) (P.product i)
end CotangentAtlas

/-! ## Action-angle tori -/
variable {P : CotangentAtlas m d X I} {D D' : Set (E d)}
open Classical in
/-- Lift from the angle torus and extend by zero off the domain. -/
def onCover (a : Base D → E d) (x : E d × E d) : E d :=
  if h : x ∈ univ ×ˢ D then a (projectBase ⟨x,h⟩) else 0
/-- Injective action-angle map, canonical in every relevant cotangent chart. -/
structure ActionCoordinates (P : CotangentAtlas m d X I) (D : Set (E d)) where
  opened : IsOpen D
  phase : Base D → X
  injective : Function.Injective phase
  continuous : Continuous (P.project ∘ phase)
  canonical : ∀ i (x : Cover D), P.project (phase (projectBase x)) ∈ (P.chart i).e.source →
    CanonicalAt (onCover ((P.chart i).e ∘ P.project ∘ phase))
      (onCover (P.momentum i ∘ phase)) x.val
namespace ActionCoordinates
/-- Intersecting leaves coincide as whole tori. -/
def Saturates (A : ActionCoordinates P D) (B : ActionCoordinates P D') :=
  ∀ (u : Base D) (v : Base D'), A.phase u = B.phase v →
    ∀ w : Base D, w.val.2 = u.val.2 →
      ∃ z : Base D', A.phase w = B.phase z ∧ z.val.2 = v.val.2
open Classical in
/-- Inverse coordinates on the image, zero elsewhere. -/
def coords (B : ActionCoordinates P D') (p : X) : Angular.Angle d × E d :=
  if h : ∃ v, p = B.phase v then h.choose.val else 0
variable (A : ActionCoordinates P D)
/-- Action component of the inverse coordinates. -/
def action (x : X) := coord d (A.coords x).2
end ActionCoordinates

variable {ι : Type*} [MeasurableSpace X] {μ : Measure X} {W : Set X}
/-- Saturated action-angle charts covering W up to a set of phase volume zero. -/
structure TorusCover (μ : Measure X) (W : Set X) (P : CotangentAtlas m d X I) (ι : Type*) where
  D : ι → Set (E d)
  A : ∀ i, ActionCoordinates P (D i)
  inside : ∀ i, range (A i).phase ⊆ W
  full : (⋃ i, range (A i).phase) =ᵐ[μ] W
  saturated : ∀ i j, (A i).Saturates (A j)
namespace TorusCover
variable (T : TorusCover μ W P ι)
/-- Equality or membership in the same angle torus at a fixed action. -/
def sameLeaf (x y : X) : Prop :=
  x = y ∨ ∃ (i : ι) (u v : Base (T.D i)),
    (T.A i).phase u = x ∧ (T.A i).phase v = y ∧ u.val.2 = v.val.2
end TorusCover
end
end Unity
end Canonical

/-! ## Smooth invariant perturbations and the action Hessian -/
namespace Probe
namespace Jets
/-- Action vectors in standard coordinates. -/
abbrev Action (d : ℕ) := Fin d → ℝ
variable {d : ℕ}
/-- Directional derivative in the ith basis direction. -/
def part (i : Fin d) (f : Action d → ℝ) (x : Action d) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)
/-- Matrix of second partial derivatives in action coordinates. -/
def hessian (f : Action d → ℝ) (x : Action d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => part i (part j f) x
end Jets
/-- A smooth real function on the normed model space. -/
structure Variation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : E → ℝ
  smooth : ContDiff ℝ ∞ val
namespace Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- All derivatives as continuous maps, including the derivative of order zero. -/
def jets (f : Variation E) (k : ℕ) : C(E, E [×k]→L[ℝ] ℝ) :=
  ⟨iteratedFDeriv ℝ k f.val, f.smooth.continuous_iteratedFDeriv (by simp)⟩
/-- The topology of uniform convergence of each derivative on compact sets. -/
instance : TopologicalSpace (Variation E) := TopologicalSpace.induced jets inferInstance
end Variation
end Probe

namespace Batch
open Probe
/-- Smooth functions on coordinate space with the topology of all derivatives. -/
abbrev FunctionSpace (d : ℕ) := Variation (Point d)
end Batch

namespace Canonical.Unity.TorusCover
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    (T : TorusCover μ W P ι)
/-- Action domain in standard coordinates. -/
abbrev Domain (i : ι) := coord (n+2) '' T.D i
open Classical in
/-- The Hamiltonian at angle zero as a function of action, extended by zero. -/
def profile (f : X → ℝ) (i : ι) (I : Rare.Box.Point (n+2)) : ℝ :=
  if hi : (coord (n+2)).symm I ∈ T.D i then
    f ((T.A i).phase ⟨(0,(coord (n+2)).symm I),mem_univ _,hi⟩)
  else 0
/-- Almost everywhere, each local action profile has nonsingular Hessian. -/
def Regular (f : X → ℝ) :=
  ∀ᵐ x ∂μ.restrict W, ∀ i, x ∈ range (T.A i).phase →
    ∀ g : Rare.Box.Point (n+2) → ℝ, f =ᶠ[𝓝 x] g ∘ (T.A i).action →
      (Probe.Jets.hessian g ((T.A i).action x)).det ≠ 0
/-- Smooth Hamiltonians constant along the specified tori. -/
def SmoothInvariant (f : X → ℝ) :=
  ContMDiff 𝓘(ℝ,Space ((n+2)+(n+2))) 𝓘(ℝ,ℝ) ∞ f ∧
  ∀ x y, T.sameLeaf x y → f x = f y
/-- Invariant smooth functions supported in the closure of W. -/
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
/-- The perturbation space for T. -/
def Variation := ↥T.space
namespace Variation
variable {T}
instance : AddCommGroup T.Variation := inferInstanceAs (AddCommGroup ↥T.space)
/-- The underlying function on phase space. -/
def val (v : T.Variation) : X → ℝ := (show ↥T.space from v).val
theorem mem (v : T.Variation) : T.SmoothInvariant v.val ∧ tsupport v.val ⊆ closure W :=
  (show ↥T.space from v).property
/-- Smooth plots from r-dimensional coordinate space to phase space. -/
abbrev Plot (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X]
    (r : ℕ) :=
  {σ : Rare.Box.Point r → X // ContMDiff 𝓘(ℝ,Rare.Box.Point r) 𝓘(ℝ,Space ((n+2)+(n+2))) ∞ σ}
/-- Restrictions of a variation to all smooth plots. -/
def traces (v : T.Variation) (r : ℕ) (σ : Plot n X r) : Batch.FunctionSpace r :=
  ⟨v.val ∘ σ.val,contMDiff_iff_contDiff.mp (v.mem.1.1.comp σ.property)⟩
/-- Compact-open smooth topology tested along all plots. -/
instance : TopologicalSpace T.Variation := TopologicalSpace.induced traces inferInstance
instance : MeasurableSpace T.Variation := borel _
end Variation
end Canonical.Unity.TorusCover

/-! ## Full classical symbol and the left quantization -/

namespace Canonical.Transport.Plane
/-- Smooth, compactly supported real cutoff. -/
structure Cut (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  val : V → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val
end Canonical.Transport.Plane

namespace Canonical.Division.Field
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Values and multilinear derivatives up to and including order k. -/
abbrev Data (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  ∀ i : Fin (k+1), E [×i.val]→L[ℝ] ℝ
/-- The full jet at x, starting with the value. -/
def field (k : ℕ) (u : E → ℝ) (x : E) : Data E k :=
  fun i => iteratedFDeriv ℝ i.val u x
end Canonical.Division.Field

namespace Toroidal.FourierLocal
variable {d : ℕ}
/-- Japanese bracket of the momentum, computed in the Euclidean norm. -/
def bracket (ξ : Point d) := Real.sqrt (1 + ‖(coord d).symm ξ‖ ^ 2)
/-- Momentum weight of order r. -/
def symbolWeight (r : ℝ) (ξ : Point d) := bracket ξ ^ r
end Toroidal.FourierLocal

namespace Canonical.Unity
open Transport Function Toroidal.FourierLocal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
/-- Position and momentum in one chart. -/
abbrev PhasePoint (d : ℕ) := E d × E d
/-- Chart point together with a real jet of order k at that point. -/
abbrev Slots (d k : ℕ) := PhasePoint d × Division.Field.Data (PhasePoint d) k
/-- Multiply a symbol by a position cutoff on the output side. -/
def outputSymbol (χ : Plane.Cut (E d)) (a : ℝ → PhasePoint d → ℂ)
    (h : ℝ) (w : PhasePoint d) := (χ.val w.1 : ℂ) * a h w
/-- Local symbol at momentum ξ as a function of position y. -/
def coordinates (a : ℝ → E d × E d → ℂ) (h : ℝ) (ξ y : Rare.Box.Point d) :=
  a h ((coord d).symm y,(coord d).symm ξ)
/-- Position derivative of order i at y, as a function of momentum. -/
def frequencyJet (a : ℝ → PhasePoint d → ℂ) (h : ℝ) (i : ℕ) (y ξ : Rare.Box.Point d) :=
  iteratedFDeriv ℝ i (coordinates a h ξ) y
/-- Position derivatives through order n have the indicated growth with one order gained after a momentum derivative. -/
def SeminormBound (r C : ℝ) (a : ℝ → PhasePoint d → ℂ) (h : ℝ) (n : ℕ) :=
  ∀ i ≤ n, ∀ y, Differentiable ℝ (frequencyJet a h i y) ∧
    ∀ ξ, ‖frequencyJet a h i y ξ‖ ≤ C * symbolWeight r ξ ∧
      ‖fderiv ℝ (frequencyJet a h i y) ξ‖ ≤ C * symbolWeight (r-1) ξ
/-- Temperate growth and uniform bounds in a right neighborhood of zero. -/
structure UniformSymbol (r : ℝ) (a : ℝ → PhasePoint d → ℂ) : Prop where
  smooth : ∀ᶠ h in 𝓝[≥] 0, HasTemperateGrowth (a h)
  estimate : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[≥] 0, SeminormBound r C a h n
/-- Order bound after every smooth localization supported in the chart. -/
def LocalOrder (U : Set (E d)) (r : ℝ) (a : ℝ → PhasePoint d → ℂ) : Prop :=
  ∀ χ : Plane.Cut (E d), tsupport χ.val ⊆ U → UniformSymbol r (outputSymbol χ a)
namespace Coefficients
/-- Principal Hamiltonian in chart i, as a complex symbol. -/
def chartTop (P : CotangentAtlas m d X I) (i : I) (f : X → ℝ) (w : PhasePoint d) : ℂ :=
  f (P.physical i w)
end Coefficients
/-- Smooth functions of local jets. The allowed jet order can grow with the coefficient index. -/
structure ClassicalRule (P : CotangentAtlas m d X I) where
  k : ℕ → ℕ
  lower : I → (j : ℕ) → Slots d (k j) → ℂ
  smooth : ∀ i j, ContDiffOn ℝ ∞ (lower i j) {p | p.1.1 ∈ (P.chart i).e.target}
namespace ClassicalRule
variable (C : ClassicalRule P)
/-- Coefficient of h to the power j+1 evaluated on the Hamiltonian. -/
def raw (i : I) (f : X → ℝ) (j : ℕ) (w : PhasePoint d) : ℂ :=
  C.lower i j (w,Division.Field.field (C.k j) (f ∘ P.physical i) w)
/-- Extend a remainder by zero for nonpositive parameters. -/
def residual (b : ℝ → PhasePoint d → ℂ) (h : ℝ) :=
  if 0 < h then b h else 0
/-- Local ellipticity and asymptotic expansion through each finite order with a uniform remainder. -/
structure ClassicalExpansion (C : ClassicalRule P) (i : I) (f : X → ℝ)
    (a : ℝ → PhasePoint d → ℂ) (r : ℝ) : Prop where
  positive : 0 < r
  elliptic : ∀ K : Set (E d), IsCompact K → K ⊆ (P.chart i).e.target →
    ∃ A c : ℝ, 0 < A ∧ 0 ≤ c ∧
      ∀ x ∈ K, ∀ ξ, symbolWeight r (coord d ξ) ≤ A * (f (P.physical i (x,ξ)) + c)
  principal : LocalOrder (P.chart i).e.target r (fun _ => Coefficients.chartTop P i f)
  rest : ∀ j, LocalOrder (P.chart i).e.target r (fun _ => C.raw i f j)
  expansion : ∀ N : ℕ, ∃ b : ℝ → PhasePoint d → ℂ,
    LocalOrder (P.chart i).e.target r (residual b) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ w : PhasePoint d, w.1 ∈ (P.chart i).e.target →
      a h w = Coefficients.chartTop P i f w +
        (∑ j : Fin N, (h:ℂ)^(j.val+1) * C.raw i f j.val w) + (h:ℂ)^(N+1)*b h w
end ClassicalRule
end Canonical.Unity

/-! ## Physical spectra, the Poisson law and consecutive spacings -/

/-- Continuous nonnegative compactly supported test function. -/
structure Test where
  f : ℝ → ℝ
  cont : Continuous f
  nonneg : ∀ t, 0 ≤ f t
  compact : HasCompactSupport f
/-- A finite labelled spectrum, allowing repeated eigenvalues. -/
structure Spectrum where
  Label : Type
  finite : Fintype Label
  level : Label → ℝ
attribute [instance] Spectrum.finite
/-- Total number of levels counted with multiplicity. -/
def Spectrum.size (s : Spectrum) : ℝ := (Fintype.card s.Label : ℝ)
open scoped Classical in
/-- Number of labels at the specified value. -/
def Spectrum.multiplicity (X : Spectrum) (r : ℝ) :=
  (Finset.univ.filter (fun i => X.level i = r)).card
namespace Matching
variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
/-- Eigenspace with explicit membership in the operator domain. -/
def eigenspace (P : E →ₗ.[ℂ] E) (r : ℝ) : Submodule ℂ E where
  carrier := {x | ∃ hx : x ∈ P.domain, P ⟨x, hx⟩ = (r : ℂ) • x}
  zero_mem' := ⟨P.domain.zero_mem, by
    change P 0 = (r : ℂ) • (0 : E)
    simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨P.domain.add_mem hx hy, ?_⟩
    change P (⟨x, hx⟩ + ⟨y, hy⟩) = _
    rw [LinearPMap.map_add, hx', hy', smul_add]
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨P.domain.smul_mem c hx, ?_⟩
    change P (c • ⟨x, hx⟩) = _
    rw [LinearPMap.map_smul, hx', smul_comm]
end Matching

namespace Toroidal
open Matching
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Count exactly the levels in the band, with their physical eigenspace dimensions. -/
def Enumerates (P : H →ₗ.[ℂ] H) (I : Set ℝ) (X : Spectrum) : Prop :=
  (∀ i, X.level i ∈ I) ∧ ∀ t ∈ I, FiniteDimensional ℂ (eigenspace P t) ∧
    X.multiplicity t = Module.finrank ℂ (eigenspace P t)
end Toroidal
section
variable {X : Type*} [MeasurableSpace X]
/-- Real-valued volume of the whole phase sublevel set. -/
def phaseSublevel (μ : Measure X) (H : X → ℝ) (x : ℝ) := μ.real (H ⁻¹' Iic x)
end

/-- Every bounded interval contains only finitely many labels. -/
abbrev LocallyFinite {I : Type} (x : I → ℝ) : Prop :=
  ∀ R : ℝ, ∃ s : Finset I, ∀ i ∉ s, R < |x i|
/-- Locally finite counting measure with integral multiplicities. -/
structure Counting where
  μ : Measure ℝ
  atoms : ∃ (I : Type) (_ : Countable I) (x : I → ℝ), LocallyFinite x ∧
    μ = Measure.sum (fun i => Measure.dirac (x i))
namespace Counting
/-- Sum of the Dirac masses of a locally finite list. -/
def ofPoints {I : Type} [Countable I] (x : I → ℝ) (hx : LocallyFinite x) : Counting :=
  ⟨_, I, inferInstance, x, hx, rfl⟩
/-- Unit interval coordinates indexed by test functions. -/
abbrev Cube := Test → unitInterval
/-- Integration against a test function. -/
def eval (m : Counting) (p : Test) : ℝ := ∫ x, p.f x ∂m.μ
/-- Laplace coordinate at a test function. -/
def lap (m : Counting) (p : Test) : ℝ := Real.exp (-m.eval p)
/-- All Laplace coordinates of the counting measure. -/
def embed (m : Counting) : Cube := fun p => ⟨m.lap p, (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg p.nonneg))⟩
/-- Vague topology, expressed via Laplace coordinates. -/
instance : TopologicalSpace Counting := TopologicalSpace.induced embed inferInstance
instance : MeasurableSpace Counting := borel Counting
instance : BorelSpace Counting := ⟨rfl⟩
/-- The unfolded spectrum relative to u in units of ε. -/
def translate (s : Spectrum) (F : ℝ → ℝ) (ε u : ℝ) : Counting :=
  ofPoints (fun i => (F (s.level i) - u) / ε)
    (fun _ => ⟨Finset.univ, fun _ h => (h (Finset.mem_univ _)).elim⟩)
end Counting

namespace Poisson
open ProbabilityTheory
/-- Uniform probability on the unit interval. -/
def uniform : Measure unitInterval := volume.comap (Subtype.val : unitInterval → ℝ)
lemma uniform_map : uniform.map Subtype.val = volume.restrict (Icc (0:ℝ) 1) := by
  rw [uniform, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap]
  simp
  rfl
instance : IsProbabilityMeasure uniform := by
  apply (Measure.isProbabilityMeasure_map_iff (f := Subtype.val)
    measurable_subtype_coe.aemeasurable).mp
  rw [uniform_map]
  exact ⟨by simp [Real.volume_Icc]⟩
/-- A count and an infinite list of potential locations within one cell. -/
abbrev Cell := ℕ × (ℕ → unitInterval)
/-- Poisson count of mean one independent of the uniform locations. -/
def cellLaw := (poissonMeasure 1).prod (Measure.infinitePi (fun _ : ℕ => uniform))
instance : IsProbabilityMeasure cellLaw := by unfold cellLaw; infer_instance
/-- One cell for each integer. -/
abbrev Draw := ℤ → Cell
/-- Independent cell laws on the whole line. -/
def law : ProbabilityMeasure Draw :=
  ⟨Measure.infinitePi (fun _ : ℤ => cellLaw), inferInstance⟩
/-- Only the first count-many locations in each cell are retained. -/
abbrev Labels («ω» : Draw) := Σ k : ℤ, Fin («ω» k).1
/-- Translate each retained location by its integer cell index. -/
def location («ω» : Draw) (z : Labels «ω») : ℝ := ((«ω» z.1).2 z.2 : ℝ) + z.1
theorem finite_cells (R : ℝ) :
    ∃ s : Finset ℤ, ∀ k ∉ s, ∀ x : unitInterval, R < |(x : ℝ) + k| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (R+1)
  refine ⟨Finset.Icc (-(n:ℤ)) n, fun k hk x => ?_⟩
  rw [Finset.mem_Icc, not_and_or] at hk
  rcases hk with h | h
  · have hh : (k : ℝ) < -(n:ℝ) := by exact_mod_cast lt_of_not_ge h
    linarith [neg_le_abs ((x:ℝ) + k), x.property.2]
  · have hh : (n : ℝ) < (k:ℝ) := by exact_mod_cast lt_of_not_ge h
    linarith [le_abs_self ((x:ℝ) + k), x.property.1]
/-- Labels in a finite set of cells. -/
def atoms («ω» : Draw) (s : Finset ℤ) : Finset (Labels «ω») :=
  s.sigma fun _ => Finset.univ
lemma localFin («ω» : Draw) : LocallyFinite (location «ω») := by
  intro R
  obtain ⟨s,hs⟩ := finite_cells R
  refine ⟨atoms «ω» s, fun z hz => hs z.1 ?_ ((«ω» z.1).2 z.2)⟩
  simpa [atoms] using hz
/-- Counting measure of all retained points. -/
def process («ω» : Draw) := Counting.ofPoints (location «ω») (localFin «ω»)
/-- Law of the Poisson process of unit intensity on the line. -/
def unitLaw := law.map process
end Poisson


namespace Gap
variable {n : ℕ}
/-- Order the labels by unfolded value, retaining repetitions. -/
def ordering (X : Spectrum) (F : ℝ → ℝ) :
    Fin (Fintype.card X.Label) ≃ X.Label :=
  let e := (Fintype.equivFin X.Label).symm
  (Tuple.sort (fun i => F (X.level (e i)))).trans e
/-- Unfolded value at index i for the chosen listing, with zero outside its range. -/
def listed (X : Spectrum) (F : ℝ → ℝ) (e : Fin n ≃ X.Label) (i : ℕ) :=
  if hi : i < n then F (X.level (e ⟨i,hi⟩)) else 0
/-- Indices whose consecutive differences strictly exceed r. -/
def adjacent (X : Spectrum) (F : ℝ → ℝ) (e : Fin n ≃ X.Label) (r : ℝ) :=
  (Finset.range (n-1)).filter (fun i => r < listed X F e (i+1) - listed X F e i)
/-- Proportion of consecutive gaps exceeding ε times t. -/
def consecutive (X : Spectrum) (F : ℝ → ℝ) (ε t : ℝ) :=
  ((adjacent X F (ordering X F) (ε*t)).card : ℝ) / ((Fintype.card X.Label - 1 : ℕ) : ℝ)
end Gap


/-- The L² exponent is the natural number two. -/
theorem exponent_two : Nat.AtLeastTwo 2 := ⟨by decide⟩
attribute [local instance] exponent_two

namespace Canonical.Unity
namespace CotangentAtlas
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    (P : CotangentAtlas m d X I) [MeasurableSpace X]
/-- Phase volume is Lebesgue measure in each cotangent chart. -/
def NormalizedVolume (μ : Measure X) : Prop :=
  ∀ i, ∀ U ⊆ P.domain i, MeasurableSet U → μ U = volume (P.read i '' U)
end CotangentAtlas
namespace TorusCover
variable {M : Type} [MeasurableSpace M]
/-- A family of possibly unbounded operators on configuration L². -/
abbrev QuantumFamily (m : Measure M) := ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m
end TorusCover
end Canonical.Unity

namespace Bilinear
open Real
open Complex hiding exp continuous_exp
/-- The oscillatory factor exp(2πis/h). -/
def scalarPhase (h : ℝ) (s : ℝ) := cexp (I * π * (2*s) / h)
end Bilinear

namespace Canonical.Transport.Plane
namespace Tail
open scoped FourierTransform
variable {d : ℕ}
/-- Fourier integrand for the left quantization with momentum h times the frequency. -/
def leftIntegrand (a : E d × E d → ℂ) (h : ℝ) (u : Amp d) (x t : E d) :=
  (𝓕 u) t * (a (x,h • t) * Bilinear.scalarPhase 1 (∑ i, t i * x i))
/-- Action of the left symbol on a Schwartz function. -/
def leftAction (a : E d × E d → ℂ) (h : ℝ) (u : Amp d) (x : E d) := ∫ t, leftIntegrand a h u x t
end Tail
end Canonical.Transport.Plane

/-- Normalized Lebesgue measure on an interval of positive length. -/
def uniformInterval (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((b-a)⁻¹) • (volume.restrict (Icc a b))

section
variable {a b u v c : ℝ}
/-- The law of the whole unfolded spectrum for an origin uniform on [u,v]. -/
def originLaw (F : ℝ → ℝ) (hu : u < v) (P : Spectrum) (ε : ℝ) :
    ProbabilityMeasure Counting :=
  ProbabilityMeasure.map (⟨uniformInterval u v, by
    constructor
    have hpos := sub_pos.mpr hu
    rw [uniformInterval, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]⟩ :
      ProbabilityMeasure ℝ) (Counting.translate P F ε)
/-- Use the Weyl scale for both the levels and the uniformly sampled origin. -/
def weylProcess (F : ℝ → ℝ) (hac : a < c) (P : Spectrum) (d : ℕ) (h : ℝ) :
    ProbabilityMeasure Counting :=
  if hh : 0 < h then
    originLaw (fun x => (h^d)⁻¹ * F x)
      (mul_lt_mul_of_pos_left hac (inv_pos.mpr (pow_pos hh d))) P 1
  else originLaw F hac P (h^d)
end
section
variable {X Y : Type} [MeasurableSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
/-- Existence of full band enumerations and the Poisson limit for every such enumeration and every subinterval of origins. -/
def PoissonPrediction (μ : Measure X) (W : Set X) (H : X → ℝ)
    (Q : ℝ → Y →ₗ.[ℂ] Y) (d : ℕ) :=
  ∀ a c : ℝ, a ≤ c → H ⁻¹' Icc a c ⊆ W → 0 < μ (H ⁻¹' Icc a c) →
    let F := phaseSublevel μ H
    F a < F c ∧
    (∃ Z : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q h) (Icc a c) (Z h)) ∧
    ∀ Z : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q h) (Icc a c) (Z h)) →
      ∀ v w (hvw : v < w), F a ≤ v → w ≤ F c →
        Tendsto (fun h => weylProcess F hvw (Z h) d h)
          (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)
end

namespace Canonical.Unity.TorusCover
variable {M X : Type} [MeasurableSpace M] {m : Measure M} [MeasurableSpace X]
/-- Weyl count and exponential gap tail in every eligible band. -/
def GapStatistics (μ : Measure X) (W : Set X) (f : X → ℝ) (q : QuantumFamily m) (d : ℕ) :=
  ∀ a b : ℝ, a ≤ b → f ⁻¹' Icc a b ⊆ W → 0 < μ (f ⁻¹' Icc a b) →
    ∀ Z : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (q h) (Icc a b) (Z h)) →
      let F := phaseSublevel μ f
      Tendsto (fun h : ℝ => h^d * (Z h).size) (𝓝[>] 0) (𝓝 (F b - F a)) ∧
      ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun h : ℝ => Gap.consecutive (Z h) F (h^d) t)
          (𝓝[>] 0) (𝓝 (Real.exp (-t)))
end Canonical.Unity.TorusCover

namespace Canonical.Unity
open Transport TorusCover
section
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}

/-- On all pairs of nested cutoffs, the operator on localized tests agrees
with the same left symbol up to a rapidly decreasing kernel. The insertion
J is specified almost everywhere on every L² input by the reciprocal
half-density, extended by zero off the chart. -/
def PhysicalKernel (P : CotangentAtlas m d X I) (i : I)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (a : ℝ → PhasePoint d → ℂ) :=
  ∃ J : Lp ℂ 2 (volume : Measure (E d)) → Lp ℂ 2 m,
    (∀ u, ∀ᵐ x ∂m, J u x = ((P.chart i).wInv x : ℂ) * u ((P.chart i).e x)) ∧
  ∀ ρ χ : Plane.Cut (E d), tsupport χ.val ⊆ (P.chart i).e.target →
    (∀ x ∈ tsupport ρ.val, χ.val =ᶠ[𝓝 x] 1) →
    ∃ R : ℝ → M × E d → ℂ,
      (∀ s : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∀ x : M, ∀ y ∈ tsupport ρ.val, ‖R h (x,y)‖ ≤ D * h^s) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, Measurable (R h) ∧
        ∀ u : Amp d, tsupport (u : E d → ℂ) ⊆ tsupport ρ.val →
          ∃ (hi : MemLp (Plane.Tail.leftAction (outputSymbol χ a h) h u) 2 volume)
            (v : (q h).domain),
            (v : Lp ℂ 2 m) = J (u.toLp 2) ∧
            ∀ᵐ x ∂m, (q h v - J (hi.toLp _)) x =
              ∫ y in tsupport ρ.val, R h (x,y) * u y

/-- Eventual self-adjointness and one full classical symbol per chart with
the specified principal Hamiltonian and prescribed lower coefficients. -/
structure ClassicalRule.Physical (C : ClassicalRule P) (f : X → ℝ) (q : QuantumFamily m) : Prop where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)
  local_symbol : ∀ i, ∃ a r, C.ClassicalExpansion i f a r ∧ PhysicalKernel P i q a

end

/-! ## The scalar theorem -/

/-- Each measured position atlas supplies smooth cotangent coordinates
and a unique phase measure in those coordinates. -/
theorem cotangent_model {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [CompactSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E d) ∞ M]
    (F : PositionAtlas m d I) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (Space (d+d)) X)
      (_ : MeasurableSpace X) (P : CotangentAtlas m d X I) (μ : Measure X),
      IsManifold 𝓘(ℝ,Space (d+d)) ∞ X ∧ SecondCountableTopology X ∧
      T2Space X ∧ BorelSpace X ∧ P.chart = F.chart ∧ P.Smooth (d+d) ∧
      P.NormalizedVolume μ ∧ ∀ ν, P.NormalizedVolume ν → ν = μ := by
  sorry

/-- Theorem 1 for full classical symbols. For any saturated full-volume
torus cover of the window and any prescribed smooth coefficient rule,
one compactly supported law in U works for all translates. For each
background the exceptional set is null simultaneously over all eligible
operators, energy bands, choices of origin interval and spectral labels. -/
theorem scalar_classical {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    [IsManifold 𝓘(ℝ,Space ((n+2)+(n+2))) ∞ X] [SecondCountableTopology X]
    [T2Space X] [BorelSpace X] [CompactSpace M] [BorelSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,E (n+2)) ∞ M] (h : P.Smooth ((n+2)+(n+2))) (hv : P.NormalizedVolume μ)
    (T : TorusCover μ W P ι) (C : ClassicalRule P)
    (ho : IsOpen W) (hw : W.Nonempty) (hc : IsCompact (closure W))
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : X → ℝ, T.SmoothInvariant f →
        ∀ᵐ v ∂(ν : Measure T.Variation),
          let H := f + v.val
          HasCompactSupport v.val ∧ T.SmoothInvariant H ∧ T.Regular H ∧
          (∀ i, ContDiffOn ℝ ∞ (T.profile H i) (T.Domain i) ∧
            (∀ x ∈ range (T.A i).phase, H x = T.profile H i ((T.A i).action x)) ∧
            ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile H i) y).det ≠ 0) ∧
          (∀ S : Set ℝ, MeasurableSet S → volume S = 0 →
            μ ((H ⁻¹' S) ∩ W) = 0) ∧
          ∀ q : QuantumFamily m, C.Physical H q →
            PoissonPrediction μ W H q (n+2) ∧ GapStatistics μ W H q (n+2) := by
  sorry

/-- Corollary 2. When the original Hamiltonian reaches the interior of
a fixed band contained over W, the perturbed band remains eligible almost
surely, its count diverges and both statistical limits hold. -/
theorem scalar_classical_band {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    [IsManifold 𝓘(ℝ,Space ((n+2)+(n+2))) ∞ X] [SecondCountableTopology X]
    [T2Space X] [BorelSpace X] [CompactSpace M] [BorelSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,E (n+2)) ∞ M] (h : P.Smooth ((n+2)+(n+2))) (hv : P.NormalizedVolume μ)
    (T : TorusCover μ W P ι) (C : ClassicalRule P)
    (ho : IsOpen W) (hw : W.Nonempty) (hc : IsCompact (closure W))
    (Q : (X → ℝ) → QuantumFamily m)
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) {a b : ℝ} (f : X → ℝ)
    (hf : T.SmoothInvariant f) (hs : f ⁻¹' Icc a b ⊆ W)
    (hx : ∃ x, a < f x ∧ f x < b)
    (ha : ∀ v ∈ U, C.Physical (f + v.val) (Q (f + v.val))) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ᵐ v ∂(ν : Measure T.Variation),
        let H := f + v.val
        let G := phaseSublevel μ H
        H ⁻¹' Icc a b ⊆ W ∧ 0 < μ (H ⁻¹' Icc a b) ∧ G a < G b ∧
        (∃ Z : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q H h) (Icc a b) (Z h)) ∧
        ∀ Z : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q H h) (Icc a b) (Z h)) →
          Tendsto (fun h => (Z h).size) (𝓝[>] 0) atTop ∧
          Tendsto (fun h => h^(n+2) * (Z h).size) (𝓝[>] 0) (𝓝 (G b - G a)) ∧
          (∀ u w (huw : u < w), G a ≤ u → w ≤ G b →
            Tendsto (fun h => weylProcess G huw (Z h) (n+2) h)
              (𝓝[>] 0) (𝓝 Poisson.unitLaw)) ∧
          ∀ t : ℝ, 0 ≤ t →
            Tendsto (fun h => Gap.consecutive (Z h) G (h^(n+2)) t)
              (𝓝[>] 0) (𝓝 (Real.exp (-t))) := by
  sorry

end Canonical.Unity
end BerryTabor

/-! ## Proposition 3. Character sectors of torus Fourier multipliers -/
namespace BerryTabor.Annular
attribute [local instance] BerryTabor.exponent_two
open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ContDiff Classical

abbrev Point (d : ℕ) := Fin d → ℝ
variable {d N : ℕ}

def kinetic (p : Point d) : ℝ := ∑ i, (p i)^2

/-- Smooth perturbations vanishing off the open annulus, with the
subspace topology of uniform convergence of all derivatives on compacts. -/
abbrev Changes (d : ℕ) := {v : Probe.Variation (Point d) //
  ∀ x, kinetic x ∉ Ioo 1 4 → v.val x = 0}
local instance smoothMeasurable : MeasurableSpace (Probe.Variation (Point d)) := borel _
local instance smoothZero : Zero (Changes d) :=
  ⟨⟨⟨fun _ => 0, contDiff_const⟩, fun _ _ => rfl⟩⟩
local instance smoothAdd : Add (Changes d) :=
  ⟨fun u v => ⟨⟨u.val.val + v.val.val, u.val.smooth.add v.val.smooth⟩, fun x hx => by
    change u.val.val x + v.val.val x = 0
    rw [u.property x hx, v.property x hx, zero_add]⟩⟩

/-- A common Borel set with compact transverse probability measures
in arbitrarily small neighborhoods of zero. -/
def Prevalent (P : Changes d → Prop) : Prop :=
  ∃ A : Set (Changes d), MeasurableSet A ∧ (∀ v ∈ A, P v) ∧
    ∀ U ∈ 𝓝 (0 : Changes d), ∃ (μ : ProbabilityMeasure (Changes d)) (K : Set (Changes d)),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ w ∂(μ : Measure (Changes d)), w ∈ K) ∧
      ∀ v : Changes d, ∀ᵐ w ∂(μ : Measure (Changes d)), v + w ∈ A

local instance circleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance circleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  AddCircle.instIsAddHaarMeasureRealHaarAddCircle

attribute [local instance] circleHaar
theorem complexTopology : IsTopologicalAddGroup ℂ := inferInstance
attribute [local instance] complexTopology

abbrev Group (d N : ℕ) := Fin d → ZMod N
abbrev Space (d : ℕ) := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))

/-- The orthonormal Fourier basis of the unit torus. -/
def modes (d : ℕ) : HilbertBasis (Fin d → ℤ) ℂ (Space d) := mFourierBasis

/-- The eigenvalue equation in Fourier coefficients, intersected with the
character condition for actual translations by g/N on Haar L². -/
def eigensector [NeZero N] (χ : AddChar (Group d N) ℂ)
    (H : Point d → ℝ) (u : Point d) (h r : ℝ) : Submodule ℂ (Space d) :=
  Submodule.span ℂ {f : Space d |
    (∀ k : Fin d → ℤ, inner ℂ (modes d k) ((r : ℂ) • f) =
      (H (fun i => h * ((k i : ℝ) + u i)) : ℂ) * inner ℂ (modes d k) f) ∧
    ∀ g : Group d N,
      let y : UnitAddTorus (Fin d) := fun i => ZMod.toAddCircle (g i)
      Lp.compMeasurePreservingₗᵢ (p := 2) ℂ _ (measurePreserving_add_left volume y) f = χ g • f}

/-- Near zero, each band eigenvalue occurs with its full sector multiplicity. -/
def Levels [NeZero N] (χ : AddChar (Group d N) ℂ) (H : Point d → ℝ)
    (θ : ℝ → Point d) (a b : ℝ) (Y : ℝ → Spectrum) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, (∀ i, (Y h).level i ∈ Icc a b) ∧ ∀ r ∈ Icc a b,
    (Y h).multiplicity r = Module.finrank ℂ ↥(eigensector χ H (θ h) h r)

/-- Proposition 3 in dimension d = n+2. One prevalent set works for all finite
translation groups, characters, shifts and interior bands. In each sector the
unfolded process with a uniform full-band origin converges weakly to the unit
Poisson process. The factor 1 / |G| = N^(-d) is already included in F. -/
theorem annular_poisson (n : ℕ) :
    Prevalent (fun v : Changes (n+2) =>
      let H := fun p => kinetic p + v.val.val p
      ∀ N : ℕ, [NeZero N] → ∀ a b : ℝ, 1 < a → a < b → b < 4 →
        let F := fun r => (Fintype.card (Group (n+2) N) : ℝ)⁻¹ * volume.real (H ⁻¹' Iic r)
        ∃ hv : F a < F b, ∀ (χ : AddChar (Group (n+2) N) ℂ) (θ : ℝ → Point (n+2)),
          (∀ h : ℝ, 0 < h → ∀ r ∈ Icc a b, FiniteDimensional ℂ ↥(eigensector χ H (θ h) h r)) ∧
          (∃ Y, Levels χ H θ a b Y) ∧
          ∀ Y, Levels χ H θ a b Y →
            Tendsto (fun h => originLaw F hv (Y h) (h^(n+2)))
              (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) := by
  sorry

end BerryTabor.Annular
