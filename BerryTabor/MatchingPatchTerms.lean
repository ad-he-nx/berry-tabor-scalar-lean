module

public import BerryTabor.MatchingWaveGrowingPhysical
public import BerryTabor.RareRapidPatch

@[expose] public section


/-!
# Compact unshifted extensions of an elliptic torus symbol

A single integer mask covers every action cutoff in a fixed bounded
patch. It is also one at each Weyl midpoint reached by short jumps
starting in the patch.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes.GrowingLower

open Set Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (lattice coord Space)
open scoped ContDiff

variable {d m : ℕ} {f : Point d → ℝ} (A : GrowingLower f) (θ : Offset d)

def patch (d m : ℕ) := {x : Space d | ‖coord d x‖ < (m:ℝ)}

theorem open_patch (d m : ℕ) : IsOpen (patch d m) :=
  isOpen_lt (coord d).continuous.norm continuous_const

theorem patch_covers {K : Set (Space d)} (hK : IsCompact K) : ∃ m : ℕ, K ⊆ patch d m := by
  obtain ⟨R,hR⟩ := (hK.image (coord d).continuous).isBounded.exists_norm_le
  obtain ⟨m,hm⟩ := exists_nat_gt R
  exact ⟨m,fun x hx => (hR _ ⟨x,hx,rfl⟩).trans_lt hm⟩

def croppedPrincipal (m : ℕ) (f : Point d → ℝ) (x : Point d) :=
  Compactification.χ m x * f x

theorem cropped_smooth (m : ℕ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (croppedPrincipal m f) := (Compactification.χ m).contDiff.mul hf

theorem cropped_support (m : ℕ) (f : Point d → ℝ) : HasCompactSupport (croppedPrincipal m f) :=
  (Compactification.χ m).hasCompactSupport.mul_right (f' := f)

theorem one_on_patch {x : Space d} (hx : x ∈ patch d m) :
    Compactification.χ m (coord d x) = 1 := by
  apply (Compactification.χ m).one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (show ‖coord d x‖ < (m:ℝ) from hx).le.trans (show (m:ℝ) ≤ m+1/2 by linarith)

theorem crop_eq {x : Space d} (hx : x ∈ patch d m) :
    croppedPrincipal m f (coord d x) = f (coord d x) := by
  rw [croppedPrincipal,one_on_patch hx,one_mul]

def terms (i : ℕ) := if i = 0 then principal (lift f) (lattice d) else A.a i

def cropped (m : ℕ) := (A.cut m).coefficients (croppedPrincipal m f)

theorem cropped_rapid (hf : ContDiff ℝ ∞ f) (m i : ℕ) : RapidModes (A.cropped m i) := by
  unfold cropped Lower.coefficients
  split_ifs
  · exact (Lower.principal_nice (cropped_smooth m hf) (cropped_support m f)).rapidModes
  · exact (A.cut m).nice i
  exact RapidModes.zero

theorem cropped_germ {x : Space d} (hx : x ∈ patch d m) {i : ℕ} (hi : i < order d) :
    AgreeAt () () x (A.cropped m i) (A.terms i) := by
  unfold AgreeAt
  filter_upwards [(open_patch _ _).mem_nhds hx] with y hy
  funext k
  by_cases hz : i = 0
  · simp only [cropped,Lower.coefficients,terms,ite_eq_left hz,Symbol.principal,lift,
      Function.comp_apply,crop_eq hy]
    split_ifs <;> rfl
  simp only [cropped,Lower.coefficients,terms,ite_eq_right hz,ite_eq_left hi,cut,mask,lift,
    Function.comp_apply,one_on_patch hy,one_smul]

theorem short_weighted {h : ℝ} (hh : |h| ≤ 1) {n : Index d}
    (hn : ‖location θ h n‖ ≤ m) :
    (A.cut m).shortCoupling θ h (basis Unit (lattice d) n) =
      ((f (location θ h n)+A.c : ℝ) : ℂ) • A.shortCoupling θ h (basis Unit (lattice d) n) := by
  rcases n with ⟨⟨⟩,n⟩
  rw [Lower.shortCoupling,shortCoupling,sum_apply,sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,smul_apply,smul_comm ((f (location θ h ((),n))+A.c : ℝ):ℂ)]
  exact congrArg (h^i • ·) (A.short_agree θ hh hn i)

end BerryTabor.Toroidal.RapidModes.GrowingLower
