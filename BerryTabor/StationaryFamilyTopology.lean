module

public import BerryTabor.StationaryCompact
public import BerryTabor.ConcentrationFamily
public import BerryTabor.MorseParameter

@[expose] public section


/-! # Smooth compact joint amplitudes give compact families for transverse stationary phase -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology Stationary MeasureTheory
open scoped ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E m → ℝ}

open Cube

variable {a : P × E m → ℂ}

theorem slice_family (ha : ContDiff ℝ ∞ a) : Family (slice a) :=
  (Family.constant ha).comp ((Family.param continuous_id).prodMk (Family.constant contDiff_id))

omit [NormedSpace ℝ P] in
theorem support_slice (p : P) :
    tsupport (slice a p) ⊆ Prod.mk p ⁻¹' tsupport a := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_const.prodMk continuous_id))
  intro x hx
  exact subset_closure (show a (p,x) ≠ 0 from hx)

omit [NormedSpace ℝ P] in
theorem compact_slice (ha : HasCompactSupport a) (p : P) :
    HasCompactSupport (slice a p) := by
  apply HasCompactSupport.of_support_subset_isCompact (ha.image continuous_snd)
  intro x hx
  exact ⟨(p,x),support_slice p (subset_closure hx),rfl⟩

def bundled (ha : HasCompactSupport a) (hd : ContDiff ℝ ∞ a) (p : P) : Amp m :=
  (compact_slice ha p).toSchwartzMap (smooth_slice hd p)

theorem continuous_bundled (ha : HasCompactSupport a) (hd : ContDiff ℝ ∞ a) :
    Continuous (bundled ha hd) := by
  apply schwartz_continuous (bundled ha hd) (slice_family hd).joint (ha.image continuous_snd)
  intro p x hx
  exact ⟨(p,x),support_slice (a := a) p hx,rfl⟩


theorem compact_range (ha : HasCompactSupport a) (hd : ContDiff ℝ ∞ a) :
    ∃ S : Set (Amp m), IsCompact S ∧ ∀ p : P, bundled ha hd p ∈ S := by
  let K := Prod.fst '' tsupport a
  refine ⟨insert 0 (bundled ha hd '' K),((ha.image continuous_fst).image
    (continuous_bundled ha hd)).insert _,?_⟩
  intro p
  by_cases hp : p ∈ K
  · exact Or.inr (mem_image_of_mem _ hp)
  left
  ext x
  exact image_eq_zero_of_notMem_tsupport (f := a) (x := (p,x))
    (fun hx => hp ⟨_,hx,rfl⟩)

end BerryTabor.Morse
