module

public import BerryTabor.CalibrationSynthesis
public import BerryTabor.CalibrationCover

@[expose] public section


/-!
# Calibrated angular expansions from local configuration coordinates

A convex open action domain and vanishing basic Liouville periods suffice
for the phase and density normalization of every pair of pieces in a
finite atlas on a compact action collar. The resulting mode estimates
apply to the integrals before any deck translation, with a single shift
determined by the atlas.
-/
noncomputable section
namespace BerryTabor.Canonical.Calibration.Configurations
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry Transport
open Rare.Box (Label)
open scoped FourierTransform ContDiff

variable {d : ℕ} {D K : Set (E d)} {J : Type*} {C : Configurations D J}

def Choice.offset (c : C.Choice) : Offset d := fun _ _ => twistVector c.lift.index

theorem Choice.offset_unique (c c' : C.Choice) (hc : Convex ℝ D) (hn : D.Nonempty) :
    c.offset = c'.offset := by
  unfold Choice.offset
  rw [c.index_unique c' hc hn]

section
variable {c : C.Choice} {S : C.Primitive} {i j : J} {a b : Cover D} {t s : ℝ}
    (L : Piece c S i a t) (R : Piece c S j b s)

def Expands : Prop :=
  ∀ (k : Label d) (g : E d × E d → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g →
    tsupport g ⊆ intersection L R k →
    ∃ (n : ℕ) (f : Fin n → LocalTerm L R k) (B : AngularOutput d),
      g = ∑ i, (f i).g ∧ (∀ x, B.b (diagPoint x) = g x) ∧
      (∀ h : ℝ, 0 < h → ∀ I J, c.sampled J h →
        (∑ i, (f i).eval h I J) = B.evaluate h I J) ∧
      (∀ x w, B.coefficients 0 () x (integerAction d w) =
        𝓕 (fun y => g (y,x)) (integerAction d w)) ∧
      (∀ r, RapidModes (B.coefficients r) ∧ RapidModes.Uniform (B.coefficients r)) ∧
      ∀ r : ℕ, ∃ M : Label d → ℝ, Summable M ∧ (∀ w, 0 ≤ M w) ∧
        ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z w : Label d,
          ‖(∑ i, (f i).eval h (Polar.actionPoint c.offset h (z+w))
              (Polar.actionPoint c.offset h z)) -
            Polar.complexEntry r c.offset B.coefficients h z w‖ ≤ M w * h^r

theorem expands : Expands L R := by
  intro k g hg hc hs
  obtain ⟨n,f,B,hf,ht,he⟩ := synthesis L R k hg hc hs
  refine ⟨n,f,B,hf,ht,he,B.leading_of_trace ht,
    fun j => ⟨B.rapid j,B.uniform j⟩,fun j => ?_⟩
  obtain ⟨M,hM,hm,herr⟩ := B.summable_error j
  refine ⟨M,hM,hm,fun h hp hl z w => ?_⟩
  rw [he h hp _ (Polar.actionPoint c.offset h z) ⟨z,rfl⟩]
  exact herr c.offset h hp hl z w

end

theorem calibrated_atlas (C : Configurations D J) (hc : Convex ℝ D)
    (x₀ J₀ : E d) (h₀ : J₀ ∈ D)
    (hz : ∀ i, cycleIntegral C.form x₀ J₀ (Pi.basisFun ℤ (Fin d) i) = 0)
    (hK : IsCompact K) (hk : K ⊆ D) :
    ∃ (c : C.Choice) (S : C.Primitive) (I : Finset (Chart c S)),
      (∀ c' : C.Choice, c.offset = c'.offset) ∧
      (∀ x : Cover D, x.val.2 ∈ K →
        ∃ (A : I) (k : Label d), (shift k x).val ∈ A.val.piece.source) ∧
      (∀ A : I, A.val.piece.unit ^ 4 = 1) ∧
      (∀ A B : I, Expands A.val.piece B.val.piece) := by
  obtain ⟨c⟩ := C.calibrate hc ⟨J₀,h₀⟩
  obtain ⟨S⟩ := C.primitive hc x₀ J₀ h₀ hz
  obtain ⟨I,hI⟩ := finite_cover c S hK hk
  exact ⟨c,S,I,fun c' => c.offset_unique c' hc ⟨J₀,h₀⟩,hI,
    fun A => A.val.piece.fourth,fun A B => expands _ _⟩

end BerryTabor.Canonical.Calibration.Configurations
