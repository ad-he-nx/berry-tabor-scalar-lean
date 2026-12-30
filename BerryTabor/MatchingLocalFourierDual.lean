module

public import BerryTabor.MatchingLocalFourierPlane

@[expose] public section


/-!
# Duality from localized smooth columns to rough domain vectors

The left symbol is evaluated only on smooth chart test waves. Summing
first over the angular modes is justified on those smooth vectors. Taking
inner products with an arbitrary L² vector gives the required weak
right-symbol identity, including exact multiplicities of frequencies.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instDualCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instDualProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

open scoped ComplexConjugate

theorem mode_synthesis {a : Point d → Angle d → ℂ} {p : Point d → ℝ} {D h : ℝ}
    (hp : ∀ x, 0 < p x) (hD : 0 ≤ D) (ha : AngularBounds p D a)
    {u w y : Vec d} (hw : Diagonal p h u w) (hy : Classical.Entries a h u y) :
    ∃ V : Label d → Vec d, HasSum V y ∧
      ∀ k n, coeff (V k) n =
        mFourierCoeff (a (latticePoint h (n-k))) k * coeff u (n-k) := by
  choose v hv hn using fun k => relative_diagonal
    (p := p ∘ latticePoint h) (a := AngularBounds.mode a k ∘ latticePoint h)
    (fun n => hp _) (envelope_nonneg hD k) (fun n => ha.estimate hD hp _ _) hw
  have he (k n) : coeff (modulate k (v k)) n =
      mFourierCoeff (a (latticePoint h (n-k))) k * coeff u (n-k) :=
    (modulate_coeff _ _ _).trans (hv _ _)
  have hs : Summable (fun k => modulate k (v k)) :=
    Summable.of_norm_bounded ((envelope_summable D).mul_right ‖w‖) (fun k => by
      rw [modulate_norm]; exact hn k)
  refine ⟨_,?_,he⟩
  convert hs.hasSum using 1
  apply Matching.coeff_ext mFourierBasis
  intro n
  apply (hy n).unique
  simpa only [he] using! coeff_sum hs.hasSum n

def FourierTable (a : ℝ → Point d → Angle d → ℂ) (h : ℝ) (k : Label d) (ξ : Point d) :=
  mFourierCoeff (a h ξ) k

theorem dual_test {a : ℝ → Point d → Angle d → ℂ} {p : Point d → ℝ} {D h : ℝ}
    (hp : Temperate p) (hD : 0 ≤ D) (ha : AngularBounds p D (a h))
    (hh : 0 < h) (hh' : h ≤ 1) (f : SquareCut (Angle d))
    (hf : ContDiff ℝ ∞ (f.val ∘ project)) {u v : Vec d}
    (hy : ∀ n : Label d, ∃ y, Classical.Entries (a h) h (plane f n) y ∧
      coeff v n = inner ℂ y u) :
    Tested f (transposeMode (FourierTable a) h) h u v := by
  intro n
  obtain ⟨w,hw⟩ := plane_diagonal hp hh hh' f hf n
  obtain ⟨y,hy,he⟩ := hy n
  obtain ⟨V,hV,hv⟩ := mode_synthesis hp.pos hD ha hw hy
  refine ⟨fun k => inner ℂ (V (-k)) u,?_,?_⟩
  · rw [he]
    exact (Equiv.neg (Label d)).hasSum_iff.mpr (hV.mapL ((innerSL ℂ).flip u))
  intro k
  have ht := (Equiv.subLeft (n-k)).hasSum_iff.mpr
    (mFourierBasis.hasSum_inner_mul_inner (V (-k)) u)
  convert ht using 1
  funext l
  let r := n-k-l
  change testCoeff f l * (transposeMode (FourierTable a) h k (latticePoint h r) *
      coeff u r) = inner ℂ (V (-k)) (mFourierBasis r) * coeff u r
  have hc : inner ℂ (V (-k)) (mFourierBasis r) = conj (coeff (V (-k)) r) :=
    (inner_conj_symm _ _).symm
  have hl : r - -k - n = -l := by unfold r; abel
  rw [hc,hv,plane_coeff,hl,map_mul,testCoeff_neg,sub_neg_eq_add,lattice_add]
  unfold transposeMode FourierTable
  ring

end BerryTabor.Toroidal.FourierLocal
