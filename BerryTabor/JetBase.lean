module

public import BerryTabor.RareVarying
public import BerryTabor.ConcentrationFamily

@[expose] public section


/-! # Local lower symbols and their affine parameter family -/
noncomputable section
namespace BerryTabor.Jet
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)
open Rare.Box.UnitGrid (Q)
open Cube (proposed weight)

structure Rule (d : ℕ) where
  R : (Point d → ℝ) → ℝ → Point d → ℝ
  germ : ∀ {f g x}, f =ᶠ[𝓝 x] g → ∀ h, R f h x = R g h x
  family : ∀ {Z E : Type} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z → E × Point d → ℝ} {a : Z → E → ℝ} {b : Z → E → Point d},
    Cube.Family f → Cube.Family a → Cube.Family b →
    Cube.Family fun z y => R (fun x => f z (y,x)) (a z y) (b z y)

variable {d : ℕ}

abbrev Params (d : ℕ) := Point d × Parameters d

def cut (Y : Params d → ℝ) (x : Point d) (w : Parameters d) :=
  (core 0 1).indicator (fun z => Y (z,w)) x

/-- Uniform bounds needed of the affine two-variable perturbation. -/
structure Bounds (Y : Point d → Parameters d → ℝ) (D : ℝ) : Prop where
  correction : Measurable (Function.uncurry Y)
  jacobian : Measurable (fun z : Params d => fderiv ℝ (Y z.1) z.2)
  regular : ∀ x, ParameterBounds (Y x) D
  size : ∀ x ∈ core 0 1, ∀ w ∈ Icc (fun _ => -1) (fun _ => 1), |Y x w| ≤ D
  lip : ∀ x ∈ core 0 1, ∀ y ∈ core 0 1, ∀ w ∈ Icc (fun _ => -1) (fun _ => 1),
    |Y y w - Y x w| ≤ D * ‖y-x‖
  mixed : ∀ x ∈ core 0 1, ∀ y ∈ core 0 1, ∀ w ∈ Icc (fun _ => -1) (fun _ => 1),
    ‖fderiv ℝ (Y y) w - fderiv ℝ (Y x) w‖ ≤ D * ‖y-x‖


variable (T : Rule d) (H : Point d → ℝ) (N : ℕ)

def Rule.symbol (h : ℝ) (x : Point d) := H x + h * T.R H h x

def adjusted (z : Cube.Varying.State d) := T.symbol (proposed H N z.1) z.2.val

def affine (c : Point d) (w : Parameters d) (x : Point d) :=
  w (.inl none) + ∑ i, w (.inl (some i)) * (x i - c i)

def change (f : Point d → ℝ) (A : ℝ) (c : Point d) (w : Parameters d) (x : Point d) :=
  f x + A * affine c w x

def response (ξ : Draw d) (h A : ℝ) (c : Point d) (p : Params d) :=
  T.R (change (proposed H N ξ) A c p.2) h p.1

def Rq (ξ : Draw d) (h : ℝ) (q : Q d h) :=
  cut (response T H N (freeze (selected d {0} (dyadicScale h)) (rest _ ξ)) h (Rare.Scale.A (weight d N) h) q.val.2.center)

def level (ξ : Draw d) (h : ℝ) (q : Q d h) (x : Point d) (v : CoeffVector d) :=
  Cube.affineLevel H N (rest _ ξ) q x v + h * Rq T H N ξ h q x (vec v)

end BerryTabor.Jet

