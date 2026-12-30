module

public import BerryTabor.ChangeSignaturePrimitive
public import BerryTabor.ChangeSignatureFourth
public import BerryTabor.ChangeDensityFactors

@[expose] public section


/-!
# Exact mixed integral on the action lattice in different configurations

Both shears, angle lifts, and physical configuration charts may differ.
The two constant phases are the ones calibrated by the same reference
Maslov lift. The integral equality is exact on the sampled right actions.
The principal coefficient is positive with its full determinant formula.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology Stationary Maslov Maslov.Geometry
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {q₀ p₀ q p Q P Q' P' : E d × E d → E d}
    {s t : ℝ} {S : E d × E d → ℝ} {F : E d → E d}
    {C : Geometry D q₀ p₀} {x : Cover D} {k : Label d}

theorem translated_angular (ho : IsOpen D) (hS : PeriodicPrimitive S D)
    (G : Generator q p x.val t) (R : Generator Q' P' (shift k x).val s)
    (m : PhaseBridge.Match Q P Q' P' x.val (latticeMap d k))
    (hf : Change q p Q P x.val F)
    (hg : ContDiff ℝ ∞ G.S) (hs : ContDiff ℝ ∞ R.S)
    (hG : fixed G S) (hR : fixed R S) (f : C.Branch) :
    ∃ B ∈ 𝓝 ((0 : Variables d),center q Q P s x.val),
    ∃ X ∈ 𝓝 x.val, ∃ M : E d × E d → ℝ,
      (∀ y ∈ X, G.z (project q p t y) = y ∧ leadingMagnitude q p Q P F s t y (M y)) ∧
    ∀ A : Data d → ℂ, tsupport A ⊆ B → ContDiff ℝ ∞ A →
    ∃ b : Actions d → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ y ∈ X, b (diagPoint y) = M y • A (diagonalData q p Q P s t x.val y)) ∧
      (∀ y ∉ X, b (diagPoint y) = 0) ∧
      ∀ h : ℝ, 0 < h → ∀ I J, onLattice C f J h →
        weightedOriginal F C f k G R A h I J = (h:ℂ)^d * angularIntegral b h I J := by
  let H := PhaseBridge.liftGenerator R m 0
  have ha := align ho hS G R m hG hR
  obtain ⟨B,hB,X,hX,M,hM,hA⟩ :=
    angular_exact_density G H F hf hg (PhaseBridge.lift_smooth R m 0 hs) ha
  refine ⟨B,hB,X,hX,M,hM,fun A hi hd => ?_⟩
  obtain ⟨b,hb,hc,hin,hout,he⟩ := hA A hi hd
  refine ⟨b,hb,hc,hin,hout,fun h hh I J hj => ?_⟩
  have hz : (signatureFactor q p Q P s t x.val : ℂ) *
      (conj (chartWeight C f q p t x : ℂ) * (chartWeight C f Q P s x : ℂ)) = 1 :=
    phase_cancels (reference C f x)
  rw [weighted_original F C f k G R m A hh I J hj,he h hh I J]
  calc
    _ = ((signatureFactor q p Q P s t x.val : ℂ) *
        (conj (chartWeight C f q p t x : ℂ) * (chartWeight C f Q P s x : ℂ))) *
        ((h:ℂ)^d * angularIntegral b h I J) := by ac_rfl
    _ = _ := by rw [hz,one_mul]

end BerryTabor.Canonical.Transport.Inertia
