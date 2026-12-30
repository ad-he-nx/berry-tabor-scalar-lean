module

public import BerryTabor.RareCriticalOperators

@[expose] public section


/-!
# Principal symbols of localized graph kernels

For each piece the critical restriction is the local principal symbol
multiplied by the amplitude factor from the chosen coordinates. This is
a pointwise identity of smooth functions. A vanishing principal symbol
therefore gives an exact gain of h by the local division theorem.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BerryTabor.Critical

variable {F Y Z : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ops : Submodule ℂ (Polar.Map F Y)}

structure Branch (ops : Submodule ℂ (Polar.Map F Y)) (σ : Z → ℂ) where
  C : Channel F Y
  admissible : C.Admits ops
  a : Param C.n C.m → ℂ
  smooth : ContDiff ℝ ∞ a
  position : Base C.n C.m → Z
  factor : Base C.n C.m → ℂ
  leading : ∀ x, gradient C.chart.phase x = 0 →
    a (0,x) = factor x * σ (position x)
  cut : Base C.n C.m → ℝ
  cutoff : ContDiff ℝ ∞ cut
  inside : tsupport cut ⊆ C.chart.K
  supported : ∀ p, cut p.2 • a p = a p

def Branch.resolution (b : Branch ops (0 : Z → ℂ)) : Piece ops where
  C := b.C
  admissible := b.admissible
  A := ⟨b.a,b.smooth,fun x hx => by rw [b.leading x hx,Pi.zero_apply,mul_zero],
    b.cut,b.cutoff,b.inside,b.supported⟩

def Covered (ops : Submodule ℂ (Polar.Map F Y)) (T : Polar.Map F Y) (σ : Z → ℂ) : Prop :=
  ∃ (N : ℕ) (p : Fin N → Branch ops σ),
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v,
      inner ℂ v (T h u) = ∑ i, (p i).C.kernel (p i).a h u v

theorem Covered.resolved {T : Polar.Map F Y} {σ : Z → ℂ}
    (ht : Covered ops T σ) (hs : σ = 0) : Resolved ops T := by
  subst σ
  obtain ⟨N,p,hp⟩ := ht
  exact ⟨N,fun i => (p i).resolution,hp⟩

end BerryTabor.Critical

namespace BerryTabor.Polar
open IntegralActions Toroidal
open Angular (Angle)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d K : ℕ} {S D : Set (Space d)} {θ : Offset d}
    {A T : Map (Angular.Physical d) Y} {p : Series d}

def SelfPair (θ : Offset d) (T : Map (Angular.Physical d) Y) : Prop :=
  ∃ s : Amplitudes d, Angular.Regular (s 0) ∧ Nonempty (Stationary.Representation 1 θ T T s)

theorem SelfPair.bounded (ht : SelfPair θ T) : small 0 T := by
  obtain ⟨s,hs,⟨F⟩⟩ := ht
  exact F.matrices.bound fun i hi => by rw [show i = 0 by omega]; exact hs

structure LocalSpace (θ : Offset d) (A : Map (Angular.Physical d) Y)
    (S : Set (Space d)) where
  ops : Submodule ℂ (Map (Angular.Physical d) Y)
  symbol : ops →ₗ[ℂ] S × Angle d → ℂ
  amplitude : S × Angle d → ℂ
  unit : ∀ z, ‖amplitude z‖ = 1
  covered : ∀ T : ops, Critical.Covered ops T.val (symbol T)
  stable : ∀ T ∈ ops, after A (pair A T) ∈ ops
  angular : ∀ (T : ops) x, Continuous (fun t => conj (amplitude (x,t)) * symbol T (x,t))
  self : ∀ T ∈ ops, SelfPair θ T
  mixed : ∀ T : ops, Nonempty (Test θ A T.val S (fun z => conj (amplitude z) * symbol T z))

namespace LocalSpace

variable (M : LocalSpace θ A S)

def scalar : ScalarClass θ A S where
  ops := M.ops
  symbol := M.symbol
  amplitude := M.amplitude
  unit := M.unit
  bounded T h := (M.self T h).bounded
  vanish T ht := ((M.covered T).resolved ht).divide
  left := M.stable
  angular := M.angular
  test T := (M.mixed T).some.limit

def calculus (hk : 0 < K)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (ho : IsOpen D) (hs : S ⊆ D) : GraphClass A (S × Angle d) :=
  M.scalar.calculus hk hp hu ho hs

end LocalSpace
end BerryTabor.Polar
