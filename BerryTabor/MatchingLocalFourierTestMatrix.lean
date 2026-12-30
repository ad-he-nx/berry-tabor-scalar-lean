module

public import BerryTabor.MatchingLocalFourierGraph

@[expose] public section


/-!
# Weak left Fourier chart equations

Test the chart operator between smooth cutoffs using its matrix elements.
The incoming vector need only be in L². The two sums correspond to the
symbol and the outer smooth multiplier. Smoothing the output and switching
to the principal operator on the smoothed local vector costs one derivative
less than the original order.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instTestMatrixCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instTestMatrixProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}


/-- Weak Fourier expression for a position test followed by an h-dependent
left quantization on a larger chart input. No output outside the test
support is required. -/
def Tested (f : SquareCut (Angle d)) (a : Label d → Point d → ℂ) (h : ℝ)
    (u v : Vec d) :=
  ∀ n : Label d, ∃ b : Label d → ℂ, HasSum b (coeff v n) ∧
    ∀ k, HasSum (fun l : Label d =>
      mFourierCoeff (fun t => (f.val t : ℂ)) l *
        (a k (latticePoint h (n-k-l)) * coeff u (n-k-l))) (b k)

def ScaleError (A : Principal d) (a : Label d → Point d → ℂ)
    (p s : Point d → ℝ) (N : ℕ) (B : Label d → ℝ) (h : ℝ) :=
  ∀ k l n : Label d,
    ‖A.mode k (latticePoint h (n+l)) * (s (latticePoint h (n+l)) : ℂ) -
        (s (latticePoint h (n+l+k)) : ℂ) * a k (latticePoint h n)‖ ≤
      h * B k * freq l ^ N * p (latticePoint h n)

/-- Matrix elements of an arbitrary left symbol. -/
def ModeEntries (L : Label d → Point d → ℂ) (h : ℝ) (u y : Vec d) :=
  ∀ n, HasSum (fun k => L k (latticePoint h (n-k)) * coeff u (n-k)) (coeff y n)

def MatrixError (L : Label d → Point d → ℂ) (a : Label d → Point d → ℂ)
    (p s : Point d → ℝ) (N : ℕ) (B : Label d → ℝ) (h : ℝ) :=
  ∀ k l n : Label d,
    ‖L k (latticePoint h (n+l)) * (s (latticePoint h (n+l)) : ℂ) -
        (s (latticePoint h (n+l+k)) : ℂ) * a k (latticePoint h n)‖ ≤
      h * B k * freq l ^ N * p (latticePoint h n)

theorem switch_matrix (f : SquareCut (Angle d)) (hs : ContDiff ℝ ∞ (f.val ∘ project))
    (N : ℕ) {B : Label d → ℝ} (hb : Summable B) (hB : ∀ k, 0 ≤ B k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : Label d → Point d → ℂ} {a : Label d → Point d → ℂ}
      {p s : Point d → ℝ} {h : ℝ}, 0 < h → (∀ ξ, 0 < p ξ) →
      MatrixError L a p s N B h →
      ∀ {u v w u' v' : Vec d}, Tested f a h u v → Diagonal p h u w →
        Diagonal s h (f.op volume u) u' → Diagonal s h v v' →
        ∃ y, ModeEntries L h u' y ∧ ‖y - v'‖ ≤ h*C * ‖w‖ := by
  let c (l : Label d) := mFourierCoeff (fun t => (f.val t:ℂ)) l
  let b (l) := ‖c l‖ * freq l ^ N
  have hb' : Summable b := weighted_series (g := asComplex f hs)
    (Complex.ofRealCLM.contDiff.comp hs) N
  have hn (l) : 0 ≤ b l := mul_nonneg (norm_nonneg _) (pow_nonneg
    (zero_le_one.trans (freq_ge _)) _)
  refine ⟨(∑' k, B k) * (∑' l, b l),mul_nonneg (tsum_nonneg hB) (tsum_nonneg hn),?_⟩
  intro L a p s h hh hp he u v w u' v' hv hw hu' hv'
  let q (k n : Label d) := L k (latticePoint h n) * (s (latticePoint h n) : ℂ)
  let r (k l n : Label d) := (s (latticePoint h (n+l+k)):ℂ) * a k (latticePoint h n)
  choose D hD hD' using fun k l => relative_diagonal
    (p := p ∘ latticePoint h) (a := fun n => q k (n+l) - r k l n) (fun n => hp _)
    (show 0 ≤ h * B k * freq l ^ N from mul_nonneg (mul_nonneg hh.le (hB k))
      (pow_nonneg (zero_le_one.trans (freq_ge l)) _)) (he k l) hw
  let z (k l) := c l • modulate l (D k l)
  have hz (k l) : ‖z k l‖ ≤ b l * (h*B k*‖w‖) := by
    unfold z
    rw [norm_smul,modulate_norm]
    exact (mul_le_mul_of_nonneg_left (hD' k l) (norm_nonneg _)).trans_eq (by unfold b; ring)
  have ht (k) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hz k) (hb'.mul_right _)
  let Z (k) := modulate k (∑' l, z k l)
  have hZ (k) : ‖Z k‖ ≤ B k * (h * (∑' l, b l) * ‖w‖) := by
    unfold Z
    rw [modulate_norm]
    refine (norm_tsum_le_tsum_norm (ht k)).trans
      (((ht k).tsum_le_tsum (hz k) (hb'.mul_right _)).trans_eq ?_)
    rw [tsum_mul_right]
    ring
  have hZ' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hZ (hb.mul_right _)
  refine ⟨(∑' k, Z k) + v',fun n => ?_,?_⟩
  · obtain ⟨g,hg,hg'⟩ := hv n
    have hu := (coeff_sum hZ'.of_norm.hasSum n).add
      (hg.mul_left (s (latticePoint h n) : ℂ))
    rw [← hv',← show coeff ((∑' k, Z k) + v') n =
      coeff (∑' k, Z k) n + coeff v' n from inner_add_right _ _ _] at hu
    convert hu using 1
    funext k
    unfold Z
    rw [modulate_coeff,hu',← mul_assoc]
    have hl := (coeff_sum (ht k).of_norm.hasSum (n-k)).add
      ((hg' k).mul_left (s (latticePoint h n):ℂ))
    symm
    apply hl.unique
    convert (coeff_sum (cut_series f hs u) (n-k)).mul_left (q k (n-k)) using 1
    funext l
    have hcut (u : Vec d) : coeff (c l • modulate l u) (n-k) =
        c l * coeff u (n-k-l) :=
      (inner_smul_right _ _ _).trans (congrArg (c l * ·) (modulate_coeff _ _ _))
    change coeff (c l • modulate l (D k l)) (n-k) + (s (latticePoint h n):ℂ) *
      (c l * (a k (latticePoint h (n-k-l)) * coeff u (n-k-l))) =
      q k (n-k) * coeff (c l • modulate l u) (n-k)
    rw [hcut,hcut,hD]
    unfold r
    rw [sub_add_cancel,sub_add_cancel]
    ring
  rw [add_sub_cancel_right]
  refine (norm_tsum_le_tsum_norm hZ').trans ((hZ'.tsum_le_tsum hZ (hb.mul_right _)).trans_eq ?_)
  rw [tsum_mul_right]
  ring

theorem switch_test (f : SquareCut (Angle d)) (hs : ContDiff ℝ ∞ (f.val ∘ project))
    (N : ℕ) {B : Label d → ℝ} (hb : Summable B) (hB : ∀ k, 0 ≤ B k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Principal d} {a : Label d → Point d → ℂ}
      {p s : Point d → ℝ} {h : ℝ}, 0 < h → (∀ ξ, 0 < p ξ) →
      ScaleError A a p s N B h →
      ∀ {u v w u' v' : Vec d}, Tested f a h u v → Diagonal p h u w →
        Diagonal s h (f.op volume u) u' → Diagonal s h v v' →
        ∃ y, A.Matrix h u' y ∧ ‖y - v'‖ ≤ h*C * ‖w‖ := by
  obtain ⟨C,hC,hc⟩ := switch_matrix f hs N hb hB
  refine ⟨C,hC,?_⟩
  intro A a p s h hh hp he u v w u' v' hv hw hu' hv'
  exact hc (L := A.mode) hh hp he hv hw hu' hv'

end BerryTabor.Toroidal.FourierLocal
