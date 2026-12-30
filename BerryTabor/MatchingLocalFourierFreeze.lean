module

public import BerryTabor.MatchingLocalFourierPack
public import BerryTabor.MatchingLocalFourierFine

@[expose] public section


/-!
# Freezing the configuration variable

Only finitely many angular Fourier coefficients need a small oscillation.
The rest are controlled by their absolutely summable envelope, before
the semiclassical limit. Summing the localized errors in L² keeps the
estimate independent of the number of angular windows.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal.Principal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff Classical

variable {d : ℕ} {K : Type} [Fintype K] (A : Principal d) (B : Windows d K)
    {h δ : ℝ} {w u y : Vec d} {b : Label d → ℝ}

theorem freeze (hb : ∀ k, 0 ≤ b k) (ho : B.Oscillation b)
    (hs : Summable (fun k => b k * A.major k)) (hδ : (∑' k, b k * A.major k) ≤ δ)
    (hw : Diagonal A.weight h u w) (hy : A.Matrix h u y) :
    ∃ z : K → Vec d, (∀ j, Diagonal (A.val (B.center j)) h u (z j)) ∧
      ‖pack (fun j => cut B j (z j - y))‖ ≤ δ * ‖w‖ := by
  obtain ⟨v,hv,he,hz⟩ := A.modes hw hy
  choose z hd ht using fun j => hz (B.center j)
  let g (k : Label d) (j : K) := cut B j (mFourier k (B.center j) • v k - modulate k (v k))
  have hg (j : K) : HasSum (fun k => g k j) (cut B j (z j - y)) :=
    (cut B j).hasSum ((ht j).sub he)
  have hc (k : Label d) : ‖pack (g k)‖ ≤ b k * A.major k * ‖w‖ := by
    refine (pack_bound (v := fun j => cut B j (v k)) (hb k)
      (fun j => cut_modulate_bound B j k (hb k) (fun t h => ho j t h k) _)).trans ?_
    rw [cut_norm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv k) (hb _)
  have hh := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hc (hs.mul_right _)
  refine ⟨z,hd,?_⟩
  rw [← (pack_sum (v := g) hg).tsum_eq]
  refine (norm_tsum_le_tsum_norm hh).trans ((hh.tsum_le_tsum hc (hs.mul_right _)).trans ?_)
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hδ (norm_nonneg _)

theorem cut_diagonal (p : K → Point d → ℝ) (hp : ∀ j, ShiftBound A.weight (p j)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {u w : Vec d} {z : K → Vec d}, Diagonal A.weight h u w →
      (∀ j, Diagonal (p j) h u (z j)) →
      ∃ v : K → Vec d, (∀ j, Diagonal (p j) h (cut B j u) (v j)) ∧
        ‖pack (fun j => v j - cut B j (z j))‖ ≤ h * L * ‖w‖ := by
  choose N C hc ht using hp
  choose M hm hm' using fun j => commute (B.cut j) (B.smooth j) (N j) (hc j)
  obtain ⟨R,hR⟩ := Finite.exists_le M
  refine ⟨max R 0 * Real.sqrt (Fintype.card K),by positivity,?_⟩
  intro h hh hh' u w z hw hz
  choose v hv he using fun j => hm' j hh (fun n => A.pos _)
    (ht j h hh hh') hw (hz j)
  refine ⟨v,hv,?_⟩
  have ha (j : K) : ‖v j - cut B j (z j)‖ ≤ h * max R 0 * ‖w‖ :=
    (he j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hR j).trans (le_max_left _ _)) hh.le) (norm_nonneg _))
  refine (pack_bound (v := fun _ => w) (show 0 ≤ h * max R 0 by positivity) ha).trans_eq ?_
  rw [pack_constant]
  ring

end BerryTabor.Toroidal.FourierLocal.Principal
