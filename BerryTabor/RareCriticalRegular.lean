module

public import BerryTabor.RareCriticalClass
public import BerryTabor.RareCriticalGlobal

@[expose] public section


/-!
# Weak kernels on regular phase patches

A localized graph operator is a sum of regular phase integrals up
to a residual family that stays in the class after division by
arbitrary powers of h. The restrictions of the leading amplitudes
to the critical manifolds are scalar multiples of the symbol in
the local phase coordinates. No division formula for operators
is among the hypotheses.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BerryTabor.Critical.Regular

open Nonstationary (Variables)

variable {F Y Z : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ops : Submodule ℂ (Polar.Map F Y)}

structure Channel (F Y : Type) where
  n : ℕ
  m : ℕ
  O : Set (Base n m)
  opened : IsOpen O
  phase : Base n m → ℝ
  smooth : ContDiff ℝ ∞ phase
  regular : Regular O phase
  weight : ℝ → F → Y → Variables n → ℂ

namespace Channel

variable (C : Channel F Y)

def kernel (a : Param C.n C.m → ℂ) (h : ℝ) (u : F) (v : Y) : ℂ :=
  ∫ x, C.weight h u v x * phaseIntegral C.phase a h x

def Admits (ops : Submodule ℂ (Polar.Map F Y)) : Prop :=
  ∀ a, Smooth C.O a → ∃ R ∈ ops,
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v, inner ℂ v (R h u) = C.kernel a h u v

theorem gain (had : C.Admits ops) {a : Param C.n C.m → ℂ} (ha : Smooth C.O a)
    (hz : ZeroOnCritical C.phase a) :
    ∃ R ∈ ops, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v, C.kernel a h u v = h * inner ℂ v (R h u) := by
  obtain ⟨b,hb,he⟩ := reduce C.smooth C.opened C.regular ha hz
  obtain ⟨R,hR,hr⟩ := had b hb
  refine ⟨R,hR,?_⟩
  filter_upwards [hr,self_mem_nhdsWithin] with h hr (hh : 0 < h)
  intro u v
  rw [hr,kernel,kernel,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [he h hh,mul_left_comm]

end Channel

structure Branch (ops : Submodule ℂ (Polar.Map F Y)) (σ : Z → ℂ) where
  C : Channel F Y
  admissible : C.Admits ops
  a : Param C.n C.m → ℂ
  smooth : Smooth C.O a
  position : {x // x ∈ C.O ∧ gradient C.phase x = 0} → Z
  factor : Base C.n C.m → ℂ
  leading : ∀ x (hx : x ∈ C.O ∧ gradient C.phase x = 0),
    a (0,x) = factor x * σ (position ⟨x,hx⟩)

theorem Branch.gain (b : Branch ops (0 : Z → ℂ)) :
    ∃ R ∈ ops, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v,
      b.C.kernel b.a h u v = h * inner ℂ v (R h u) := by
  apply b.C.gain b.admissible b.smooth
  intro x hx
  by_cases ho : x ∈ b.C.O
  · rw [b.leading x ⟨ho,hx⟩,Pi.zero_apply,mul_zero]
  · obtain ⟨K,hK,_,hk⟩ := b.smooth.compact
    exact hk (0,x) (fun h => ho (hK h))

def Residual (ops : Submodule ℂ (Polar.Map F Y)) (E : Polar.Map F Y) : Prop :=
  ∀ m : ℕ, (fun h : ℝ => h⁻¹ ^ m • E h) ∈ ops

theorem Residual.zero : Residual ops 0 := by
  intro m
  simp only [Pi.zero_apply,smul_zero]
  exact ops.zero_mem

def Covered (ops : Submodule ℂ (Polar.Map F Y)) (T : Polar.Map F Y) (σ : Z → ℂ) : Prop :=
  ∃ (N : ℕ) (p : Fin N → Branch ops σ) (E : Polar.Map F Y), Residual ops E ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v,
      inner ℂ v (T h u) = (∑ i, (p i).C.kernel (p i).a h u v) + inner ℂ v (E h u)

theorem Covered.of_exact {T : Polar.Map F Y} {σ : Z → ℂ} {N : ℕ}
    (p : Fin N → Branch ops σ)
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u v,
      inner ℂ v (T h u) = ∑ i, (p i).C.kernel (p i).a h u v) : Covered ops T σ := by
  refine ⟨N,p,0,Residual.zero,?_⟩
  simpa using he

theorem Covered.divide {T : Polar.Map F Y} {σ : Z → ℂ}
    (ht : Covered ops T σ) (hs : σ = 0) :
    ∃ R ∈ ops, ∀ᶠ h : ℝ in 𝓝[>] 0, T h = h • R h := by
  subst σ
  obtain ⟨N,p,E,hE,hp⟩ := ht
  choose R hr he using fun i => (p i).gain
  let V : Polar.Map F Y := fun h => h⁻¹ • E h
  have hV : V ∈ ops := by simpa [V] using hE 1
  refine ⟨(∑ i, R i)+V,ops.add_mem (ops.sum_mem fun i _ => hr i) hV,?_⟩
  filter_upwards [hp,eventually_all.mpr he,self_mem_nhdsWithin] with h hp he (hh : 0 < h)
  have hv : h • V h = E h := smul_inv_smul₀ hh.ne' _
  rw [Pi.add_apply,smul_add,hv]
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [hp,Finset.sum_apply,add_apply,smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ),sum_apply,inner_add_right,inner_smul_right,
    inner_sum,Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => he i u v)

end BerryTabor.Critical.Regular
namespace BerryTabor.Polar
open IntegralActions Toroidal
open Angular (Angle)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d K : ℕ} {S D : Set (Space d)} {θ : Offset d}
    {A : Map (Angular.Physical d) Y} {p : Series d}


structure PhaseSpace (θ : Offset d) (A : Map (Angular.Physical d) Y)
    (S : Set (Space d)) where
  ops : Submodule ℂ (Map (Angular.Physical d) Y)
  symbol : ops →ₗ[ℂ] S × Angle d → ℂ
  amplitude : S × Angle d → ℂ
  unit : ∀ z, ‖amplitude z‖ = 1
  covered : ∀ T : ops, Critical.Regular.Covered ops T.val (symbol T)
  stable : ∀ T ∈ ops, after A (pair A T) ∈ ops
  angular : ∀ (T : ops) x, Continuous (fun t => conj (amplitude (x,t)) * symbol T (x,t))
  self : ∀ T ∈ ops, SelfPair θ T
  mixed : ∀ T : ops, Nonempty (Test θ A T.val S (fun z => conj (amplitude z) * symbol T z))

namespace PhaseSpace

variable (M : PhaseSpace θ A S)

def scalar : ScalarClass θ A S where
  ops := M.ops
  symbol := M.symbol
  amplitude := M.amplitude
  unit := M.unit
  bounded T h := (M.self T h).bounded
  vanish T ht := (M.covered T).divide ht
  left := M.stable
  angular := M.angular
  test T := (M.mixed T).some.limit

def calculus (hk : 0 < K)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (ho : IsOpen D) (hs : S ⊆ D) : GraphClass A (S × Angle d) :=
  M.scalar.calculus hk hp hu ho hs

end PhaseSpace
end BerryTabor.Polar
