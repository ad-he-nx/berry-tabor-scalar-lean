module

public import BerryTabor.RarePolarSignal

@[expose] public section


/-!
# Scalar detection of the principal graph symbol

The principal symbol law for AA*T need not be assumed. The only test
is the leading Fourier coefficient of a pairing with the fixed
preliminary quantizer A. The local Gram calculation preserves this
pairing. Completeness of the torus characters recovers the whole
principal symbol, since the amplitude of A has modulus one.
-/

open Filter Topology MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal UnitAddTorus
open Rare.Box (Label)
open Angular (Angle)

local instance polarScalarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance polarScalarProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance polarScalarHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d K : ℕ} {S D : Set (Space d)} {p : Series d} {θ : Offset d}
    {A : Map (Angular.Physical d) Y}

theorem fourier_unique {f g : Angle d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ w : Label d, mFourierCoeff f w = mFourierCoeff g w) : f = g := by
  let F : C(Angle d,ℂ) := ⟨f,hf⟩
  let G : C(Angle d,ℂ) := ⟨g,hg⟩
  have hh : F.toLp 2 volume ℂ = G.toLp 2 volume ℂ := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext w
    rw [mFourierBasis_repr,mFourierBasis_repr,mFourierCoeff_toLp,mFourierCoeff_toLp]
    exact he w
  exact congrArg (fun u : C(Angle d,ℂ) => (u : Angle d → ℂ))
    (ContinuousMap.toLp_injective volume hh)

structure ScalarClass (θ : Offset d) (A : Map (Angular.Physical d) Y)
    (S : Set (Space d)) where
  ops : Submodule ℂ (Map (Angular.Physical d) Y)
  symbol : ops →ₗ[ℂ] S × Angle d → ℂ
  amplitude : S × Angle d → ℂ
  unit : ∀ z, ‖amplitude z‖ = 1
  bounded : ∀ T ∈ ops, small 0 T
  vanish : ∀ T : ops, symbol T = 0 →
    ∃ R ∈ ops, ∀ᶠ h : ℝ in 𝓝[>] 0, T.val h = h • R h
  left : ∀ T ∈ ops, after A (pair A T) ∈ ops
  angular : ∀ (T : ops) x, Continuous (fun t => conj (amplitude (x,t)) * symbol T (x,t))
  test : ∀ (T : ops) (x : S) (w : Label d),
    Tendsto (signal θ A T.val x w) (𝓝[>] 0)
      (𝓝 (mFourierCoeff (fun t => conj (amplitude (x,t)) * symbol T (x,t)) w))

namespace ScalarClass

variable (C : ScalarClass θ A S)

theorem principal (hk : 0 < K)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (ho : IsOpen D) (hs : S ⊆ D) (T : C.ops) :
    C.symbol ⟨_,C.left T.val T.property⟩ = C.symbol T := by
  let U : C.ops := ⟨_,C.left T.val T.property⟩
  funext ⟨x,t⟩
  have he := fourier_unique (C.angular T x) (C.angular U x) (fun w => by
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique ((C.test T x w).sub (C.test U x w))
      (signal_decay hk hp hu ho (hs x.property) (C.bounded _ T.property) w))
  have hn : conj (C.amplitude (x,t)) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [RCLike.norm_conj,C.unit]
    norm_num
  exact (mul_left_cancel₀ hn (congrFun he t)).symm

def calculus (hk : 0 < K)
    (hp : RapidModes.Represents θ K (pair (fourier A) (fourier A)) p) (hu : UnitOn p D)
    (ho : IsOpen D) (hs : S ⊆ D) : GraphClass A (S × Angle d) where
  ops := C.ops
  symbol := C.symbol
  amplitude := C.amplitude
  unit := C.unit
  bounded := C.bounded
  vanish := C.vanish
  left := C.left
  product T z := by
    rw [C.principal hk hp hu ho hs T,Complex.mul_conj,Complex.normSq_eq_norm_sq,C.unit]
    simp

end ScalarClass
end BerryTabor.Polar
