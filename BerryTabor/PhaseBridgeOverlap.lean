module

public import BerryTabor.PhaseBridgeLift
public import BerryTabor.PhaseBridgeRegular

@[expose] public section


/-!
# Mixed-shear overlap of independently centered canonical patches

No alignment of the origins, equality of shear parameters, or absence
of caustics is required. The transition cost is the difference of the
two corrected action values at a *single* common point and the linear
term for changing the angle lift. The exact oscillatory identity retains
this cost even away from the integration support.
-/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p q' p' : E d × E d → E d} {s t : ℝ}
    {a b x u v : E d × E d} {δ : E d}

def raw (S T : E d × E d → ℝ) (t s : ℝ) (A : E d × E d → ℂ)
    (y I J : E d) (h : ℝ) : ℂ :=
  ∫ w : E d × E d, A w * oscillation h
    (phase T s (w.1,w.2,J) - phase S t (w.1,y,I))

theorem oscillation_add (h X Y : ℝ) :
    oscillation h (X+Y) = oscillation h X * oscillation h Y := by
  unfold oscillation
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

section
variable (G : Generator q p x t) (H : Generator q' p' (x+(δ,0)) s)
    (m : Match q p q' p' x δ)

theorem exact_factor (k : ℝ) (A : E d × E d → ℂ) (w : E d × E d) (I : E d) (h : ℝ) :
    let Y := project q p t x + w
    raw G.S H.S t s A Y.1 I Y.2 h =
      physical G (liftGenerator H m k) A w I h * oscillation h (⟪Y.2,δ⟫ + k) := by
  intro Y
  unfold raw physical
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  have he : phase H.S s (z.1,z.2,Y.2) - phase G.S t (z.1,Y.1,I) =
      (phase (adjusted H.S δ k) s (z.1,z.2,Y.2) - phase G.S t (z.1,Y.1,I)) +
        (⟪Y.2,δ⟫ + k) := by
    simp only [phase,adjusted]
    ring
  rw [he,oscillation_add,mul_assoc]
  rfl

/-- An immediate entry point for the lattice cancellation rule. The
cancellation equation needs to be evaluated only at phase zero. -/
theorem cancelled (k : ℝ) (A : E d × E d → ℂ) (w : E d × E d) (I : E d) (h : ℝ) (χ : ℂ)
    (hc : oscillation h (⟪(project q p t x + w).2,δ⟫ + k) * χ = 1) :
    let Y := project q p t x + w
    raw G.S H.S t s A Y.1 I Y.2 h * χ =
      physical G (liftGenerator H m k) A w I h := by
  intro Y
  rw [exact_factor G H m k,mul_assoc,hc,mul_one]

end

variable (G : Patch q p a t) (H : Patch q' p' b s)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- At δ = 0 this also handles two different shears representing the same
local canonical map. Both phases can be chosen independently up to constants. -/
theorem mixed_patches (hu : u ∈ G.D) (hv : v ∈ H.D)
    (hx : G.z u = x) (hy : H.z v = x + (δ,0)) (m : Match q p q' p' x δ) :
    let L := recenterAt G hu hx
    let R := recenterAt H hv hy
    let k := action R (x+(δ,0)) - ⟪x.2,δ⟫ - action L x
    PhysicalExpansion L (liftGenerator R m k) Z := by
  intro L R k
  apply physical_expansion _ _ Z (lift_smooth R m k H.smooth)
  rw [primitive_iff,lift_action]
  unfold k
  ring

/-- When both phases were normalized by cover primitives, the transition
constant is exactly their difference. -/
theorem aligned_patches (hu : u ∈ G.D) (hv : v ∈ H.D)
    (hx : G.z u = x) (hy : H.z v = x + (δ,0)) (m : Match q p q' p' x δ)
    {F F' : E d × E d → ℝ} (hf : Deck.Aligned G F) (hg : Deck.Aligned H F') :
    PhysicalExpansion (recenterAt G hu hx)
      (liftGenerator (recenterAt H hv hy) m (F' (x+(δ,0)) - F x)) Z := by
  apply physical_expansion _ _ Z (lift_smooth _ _ _ H.smooth)
  rw [primitive_iff,lift_action,aligned_action G hu hx hf,aligned_action H hv hy hg,
    Prod.fst_add,Prod.snd_add,add_zero,inner_add_left,real_inner_comm x.2 δ]
  ring

end BerryTabor.Canonical.PhaseBridge
