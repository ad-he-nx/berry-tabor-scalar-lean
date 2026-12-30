module

public import BerryTabor.DivisionOffDiagonal
public import BerryTabor.DivisionClassicalFormula
public import BerryTabor.MatchingLocalFourierPeriodic

@[expose] public section


/-!
# Reading the complete symbol in a Euclidean coordinate patch

Only the ordinary Euclidean waves are tested. Their outputs need
to agree with the symbol locally, on the smaller open set V.
-/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal.Coordinate
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

attribute [local instance] instDivCircle instDivProb

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}
    {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {A : Coordinate m π μ d} {a : Point d → Angle d → ℂ}
    {h : ℝ} {f g : SquareCut (Angle d)}
    {I : Vec d →L[ℂ] Lp ℂ 2 m}

open Stationary Canonical.Transport Canonical.Transport.Plane
open Canonical (PhysicalSpace)
open scoped RealInnerProductSpace
open IntegralActions (coord)
variable {U : Source m d X} {C : Lp ℂ 2 m →L[ℂ] PhysicalSpace d}
    {ρ : Cut (E d)} {V : Set (E d)} {o : Point d}
    {b : ℝ → Point d → Angle d → ℂ}
    {q : ℝ → E d → E d → ℂ}

/-- Complete symbol measured on a patch cut off by a larger patch. -/
def Euclidean (U : Source m d X) (C : Lp ℂ 2 m →L[ℂ] PhysicalSpace d)
    (ρ : Cut (E d)) (V : Set (E d))
    (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (q : ℝ → E d → E d → ℂ) :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s : E d, ∃ v : (P h).domain,
    (v : Lp ℂ 2 m) = U.insert ((ρ.wave s).toLp 2) ∧
    ∀ᵐ x ∂volume, x ∈ V →
      C (P h v) x = q h (h • s) x * Bilinear.oscillation 1 ⟪x,s⟫

/-- A periodic extension agrees with the complete symbol on the patch. -/
def PeriodicOn (V : Set (E d)) (q : ℝ → E d → E d → ℂ)
    (b : ℝ → Point d → Angle d → ℂ) :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ξ x, x ∈ V → q h ξ x = b h (coord d ξ) (torus x)

theorem wave_coset (x : E d) (n : Label d) :
    Bilinear.oscillation 1 ⟪x,FourierLocal.momentum 1 n⟫ = mFourier n (torus x) := by
  rw [character,Bilinear.oscillation]
  congr 1
  push_cast
  ring

theorem momentum_lattice (h : ℝ) (n : Label d) :
    coord d (h • FourierLocal.momentum 1 n) = latticePoint h n := by
  have he : h • FourierLocal.momentum 1 n = FourierLocal.momentum h n := by
    ext i
    rw [PiLp.smul_apply,momentum_apply,momentum_apply,smul_eq_mul,one_mul]
  rw [he,FourierLocal.momentum,ContinuousLinearEquiv.apply_symm_apply]

theorem Euclidean.characters (he : Euclidean U C ρ V P q) (hb : PeriodicOn V q b)
    (hi : ∀ n : Label d, I (mFourierBasis n) = U.insert ((ρ.wave (FourierLocal.momentum 1 n)).toLp 2))
    (hv : ∀ t ∈ A.domain, rep o t ∈ V)
    (ht : ∀ (u : Lp ℂ 2 m) (χ : E d → ℂ),
      (∀ᵐ x ∂volume, x ∈ V → C u x = χ x) →
        ∀ᵐ t ∂volume, t ∈ A.domain → A.pull u t = χ (rep o t)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, A.Characters I (P h) h (b h) := by
  filter_upwards [he,hb] with h hh hq
  intro n
  obtain ⟨v,hv',hx⟩ := hh (FourierLocal.momentum 1 n)
  refine ⟨v,hv'.trans (hi n).symm,?_⟩
  filter_upwards [ht (P h v) _ hx,coeFn_mFourierLp 2 n] with t hu hn
  intro ha
  rw [hu ha,hq _ _ (hv t ha),wave_coset,momentum_lattice,torus_rep,coe_mFourierBasis,hn]

end BerryTabor.Toroidal.FourierLocal.Coordinate
