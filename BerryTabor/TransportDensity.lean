module

public import BerryTabor.CanonicalPhysical
public import BerryTabor.TransportPulled

@[expose] public section


/-! # Localizing a physical half-density in a different base chart

A transition is data on the configuration atlas. Its requirements are
independent of the action chart, column amplitude, h, and symbol of P.
The identities for L² representatives are proved by quasi-invariance
with the vanishing Jacobian sets removed.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal
open scoped ContDiff

variable {d : ℕ} {X M : Type} [MeasurableSpace M] {μ : Measure M}

/-- A chart from which compactly cut off Euclidean half-densities are
    inserted into the configuration space. -/
structure Source (μ : Measure M) (d : ℕ) (X : Type) where
  inverse : HalfDensityMap (volume : Measure (E d)) μ
  cut : SquareCut M
  physical : E d × E d → X

namespace Source

variable (U : Source μ d X) (V : BaseChannel μ (volume : Measure (E d)))
    (target : E d × E d → X)

def insert : PhysicalSpace d →L[ℂ] Lp ℂ 2 μ :=
  (U.cut.op μ).comp U.inverse.pull

def weight (x : E d) : ℂ :=
  ((V.amplitude x * V.χ.val (V.fromChart x) : ℝ) : ℂ) *
    ((U.cut.val (V.fromChart x) : ℂ) * (U.inverse.amplitude (V.fromChart x) : ℂ))

structure Transition where
  f : E d → E d
  c : E d → ℂ
  smooth : ContDiff ℝ ∞ f
  regular : ContDiff ℝ ∞ c
  compact : HasCompactSupport c
  compatible : Compatible target U.physical f c
  density : ∀ᵐ x ∂(volume : Measure (E d)), U.weight V x = c x
  agrees : ∀ᵐ x ∂(volume : Measure (E d)), c x ≠ 0 →
    U.inverse.fromChart (V.fromChart x) = f x

theorem insert_apply (u : PhysicalSpace d) :
    ∀ᵐ y ∂μ, U.insert u y =
      (U.cut.val y : ℂ) * ((U.inverse.amplitude y : ℂ) * u (U.inverse.fromChart y)) := by
  filter_upwards [U.cut.op_apply (U.inverse.pull u),U.inverse.pull_apply u] with y hy hz
  rw [insert,ContinuousLinearMap.comp_apply,hy,hz]

theorem measured (u : PhysicalSpace d) {v : E d → ℂ}
    (hu : ∀ᵐ x ∂(volume : Measure (E d)), u x = v x) :
    ∀ᵐ x ∂(volume : Measure (E d)), V.channel (U.insert u) x =
      U.weight V x * v (U.inverse.fromChart (V.fromChart x)) := by
  filter_upwards [V.channel_apply (U.insert u),V.ae_local (U.insert_apply u),
    V.ae_local (U.inverse.ae_local hu)] with x he ha hb
  rw [he,weight]
  by_cases hx : V.amplitude x = 0
  · simp [hx]
  rw [ha hx]
  by_cases hy : U.inverse.amplitude (V.fromChart x) = 0
  · simp [hy]
  rw [hb hx hy]
  simp only [mul_assoc]

variable {U V target} (τ : U.Transition V target)

theorem Transition.read (u : PhysicalSpace d) {v : E d → ℂ}
    (hu : ∀ᵐ x ∂(volume : Measure (E d)), u x = v x) :
    ∀ᵐ x ∂(volume : Measure (E d)), V.channel (U.insert u) x = τ.c x * v (τ.f x) := by
  filter_upwards [U.measured V u hu,τ.density,τ.agrees] with x he hc hf
  rw [he,hc]
  by_cases h : τ.c x = 0
  · simp [h]
  rw [hf h]

variable {q p : E d × E d → E d} {r : E d × E d} {t : ℝ}
    {G : Patch q p r t} {W : Window G} {L : Set (E d)} {S : Set X}

/-- Exact change of configuration variables, including both density factors. -/
theorem Transition.column (A : W.Column) (hL : InTube U.physical G L S)
    (h : ℝ) (I : E d) :
    V.channel (U.insert (vector G.smooth A.smooth A.compact t h I)) =
      (pull A τ.smooth τ.regular τ.compact τ.compatible hL).col h I := by
  have he : ∀ᵐ x ∂(volume : Measure (E d)), vector G.smooth A.smooth A.compact t h I x =
      columnScale d t h * state G.S t A.a h I x := by
    filter_upwards [Lp.coeFn_smul (columnScale d t h) (rawVector G.smooth A.smooth A.compact t h I),
      (state_mem G.smooth A.smooth A.compact t h I).coeFn_toLp] with x hx hy
    rw [vector,hx,Pi.smul_apply,rawVector,hy,smul_eq_mul]
  apply Lp.ext
  filter_upwards [τ.read _ he,col_pull A τ.smooth τ.regular τ.compact τ.compatible hL h I]
    with x hx hy
  exact hx.trans hy.symm

end Source
end BerryTabor.Canonical.Transport
