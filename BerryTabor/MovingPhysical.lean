module

public import BerryTabor.MovingLaw
public import BerryTabor.MatchingFrameLaw

@[expose] public section


/-! # The common physical h on all cubes -/
noncomputable section
namespace BerryTabor.Batch.Moving
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)

variable {m d : ℕ} (F : Fin m → Frame d) {L : ℝ} {H : ℝ → Point d → ℝ}

def normalized (L : ℝ) (H : ℝ → Point d → ℝ) (t : ℝ) (i : Fin m) :=
  H (t*L) ∘ (F i).chart L

lemma normalized_smooth (hH : ContDiff ℝ ∞ (Function.uncurry H)) :
    Smooth (normalized F L H) := by
  intro i
  exact hH.comp ((contDiff_fst.mul contDiff_const).prodMk ((F i).chart_smooth L |>.comp contDiff_snd))

theorem physical_rational (hL : 0 < L) (hf : ContDiff ℝ ∞ (H 0))
    (hp : ∀ i, ∀ x ∈ core (F i).lo L,
      if (F i).rev then partial₀ (H 0) x < 0 else 0 < partial₀ (H 0) x)
    (hs : Simultaneous (normalized F L H)) (u : ℝ → Point d) :
    RationalLaw d (fun h => actions F L (H h) h (u h)) (actionsProfile F (H 0) hL) := by
  have hi (i) : Cube.Increasing (normalized F L H 0 i) := by
    rw [normalized,zero_mul]
    exact (F i).increasing hL hf (hp i)
  have he := (hs hi (fun t => twists F L (t*L) (u (t*L)))).rescale hL
  have hn (h : ℝ) : normalized F L H (h/L) = fun k => H h ∘ (F k).chart L := by
    funext k
    rw [normalized,div_mul_cancel₀ _ hL.ne']
  simpa only [grid,hn,normalized,div_mul_cancel₀ _ hL.ne',zero_mul,actions,actionsProfile] using he

end BerryTabor.Batch.Moving

