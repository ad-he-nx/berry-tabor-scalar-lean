module

public import BerryTabor.Word
public import BerryTabor.Divisor

@[expose] public section


/-!
# Finite normal form by unitary conjugation

Each current coefficient is taken from the fully conjugated operator.
Terms left at earlier stages are retained when computing later ones.
-/
noncomputable section
namespace BerryTabor.Symbol
open Filter Set Topology
open scoped Classical

abbrev Modes (J E L : Type) := J → E → L → ℂ

variable {J E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] {K : ℕ}

def divisor (ω : J → E → E) (j : J) (x k : E) := inner ℝ k (ω j x)
def principal (H : J → E → ℝ) (L : Submodule ℤ E) : Modes J E L :=
  fun j x k => if (k : E) = 0 then (H j x : ℂ) else 0

def multiplier (ω : J → E → E) (δ : ℝ) (τ : ℕ) (q : Modes J E L) : Modes J E L :=
  fun j x k => Complex.I * Matching.generator (q j x k)
    (divisor ω j x k) (scaled δ τ ‖k‖ (divisor ω j x k))

/-- The extra symbol-calculus facts needed on the torus. The multiplier
hypothesis concerns quantization of a single skew symbol, prior to any
commutator or conjugation. -/
structure WeylRules (C : Calculus A (Modes J E L) K) (H : J → E → ℝ)
    (ω : J → E → E) where
  quantize : ℕ → Modes J E L → Family A
  skew : ∀ {Q : Family A}, Q ∈ C.ops → (∀ h, IsSelfAdjoint (Q h)) →
    ∀ m : ℕ, m+1 < K → ∀ δ : ℝ, 0 < δ → ∀ τ : ℕ, 0 < τ →
    let X := quantize m (multiplier ω δ τ (C.c (m+1) Q))
    X ∈ C.ops ∧ (∀ h, X h ∈ skewAdjoint A) ∧ Vanishes C.c K m X ∧
      C.c m X = multiplier ω δ τ (C.c (m+1) Q)
  leading : ∀ {X Y : Family A} {m : ℕ}, X ∈ C.ops → Y ∈ C.ops → m+1 < K →
    Vanishes C.c K m X → C.c 0 Y = principal H L →
    ∀ j x k, C.c (m+1) (bracket X Y) j x k =
      -(divisor ω j x k : ℂ) * C.c m X j x k


variable {C : Calculus A (Modes J E L) K} {H : J → E → ℝ} {ω : J → E → E}
  {δ : ℝ} {τ : ℕ} (R : WeylRules C H ω)

include R in
theorem WeylRules.step {Q : Family A} (hq : Q ∈ C.ops)
    (hs : ∀ h, IsSelfAdjoint (Q h)) (hp : C.c 0 Q = principal H L)
    {m : ℕ} (hm : m+1 < K) (hδ : 0 < δ) (hτ : 0 < τ) :
    let X := R.quantize m (multiplier ω δ τ (C.c (m+1) Q))
    X ∈ C.ops ∧ (∀ h, X h ∈ skewAdjoint A) ∧ rotate X Q ∈ C.ops ∧
      (∀ i ≤ m, C.c i (rotate X Q) = C.c i Q) ∧
      ∀ j x k, C.c (m+1) (rotate X Q) j x k =
        C.c (m+1) Q j x k * (1 - (scaled δ τ ‖k‖ (divisor ω j x k) : ℂ)) := by
  obtain ⟨hx,hsk,hv,he⟩ := R.skew hq hs m hm δ hδ τ hτ
  obtain ⟨hr,hl⟩ := C.rotate_low hx hq hv hm hsk
  refine ⟨hx,hsk,hr,?_,?_⟩
  · intro i hi
    have hh := C.gain (n := 0) hx hq hv (fun l _ h => by omega) i (by omega) (by omega)
    rw [hl _ (by omega),hh,add_zero]
  intro j x k
  rw [hl _ le_rfl]
  simp only [Pi.add_apply, R.leading hx hq hm hv hp, he, multiplier]
  rw [← Matching.homological_identity (C.c (m+1) Q j x k) (divisor ω j x k) (scaled δ τ ‖k‖ (divisor ω j x k)) (fun h => by rw [h]; exact scaled_zero _ _ _)]
  ring

/-- All orders through m vanish away from the doubled resonant slabs. -/
def Localized (C : Calculus A (Modes J E L) K) (ω : J → E → E)
    (δ : ℝ) (τ m : ℕ) (Q : Family A) : Prop :=
  ∀ i ≤ m, ∀ j x (k : L), 2 * δ < |divisor ω j x k| * ‖k‖ ^ τ → C.c i Q j x k = 0


def WeylRules.steps (P : Family A) (δ : ℝ) (τ : ℕ) : ℕ → Family A
  | 0 => 1
  | m+1 =>
    let W := WeylRules.steps P δ τ m
    append W (R.quantize m (multiplier ω δ τ (C.c (m+1) (twist W P))))

theorem WeylRules.normalize {P : Family A} (hop : P ∈ C.ops)
    (hs : ∀ h, IsSelfAdjoint (P h)) (hp : C.c 0 P = principal H L)
    (hδ : 0 < δ) (hτ : 0 < τ) (m : ℕ) (hm : m < K) :
    let W := R.steps P δ τ m
    Word C W ∧ twist W P ∈ C.ops ∧ C.c 0 (twist W P) = principal H L ∧
      Localized C ω δ τ m (twist W P) := by
  induction m with
  | zero =>
    simp only [WeylRules.steps]
    refine ⟨Word.start, ?_⟩
    rw [twist_one]
    refine ⟨hop,hp,?_⟩
    intro i hi j x k hh
    have hk : (k : E) ≠ 0 := by
      intro hz
      simp only [divisor,hz,inner_zero_left,abs_zero,zero_mul] at hh
      linarith
    simp [Nat.eq_zero_of_le_zero hi,hp,principal,hk]
  | succ m ih =>
    let W := R.steps P δ τ m
    obtain ⟨hw,hq,h0,hl⟩ := ih (by omega)
    obtain ⟨hx,hsk,hrot,hprev,hnew⟩ :=
      R.step hq (hermitian_twist W hs) h0 hm hδ hτ
    rw [WeylRules.steps]
    dsimp only
    refine ⟨hw.step hx hsk,?_⟩
    rw [twist_append _ P hsk]
    refine ⟨hrot,(hprev 0 (Nat.zero_le _)).trans h0,?_⟩
    intro i hi j x k hh
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · rw [hnew, scaled_off hδ (norm_nonneg k) hh]
      simp
    rw [hprev i (by omega)]
    exact hl i (by omega) j x k hh

end BerryTabor.Symbol
