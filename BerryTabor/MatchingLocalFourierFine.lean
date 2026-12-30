module

public import BerryTabor.MatchingLocalFourierWindows

@[expose] public section


/-! # Uniform angular freezing for finitely many absolutely summable mode envelopes -/
noncomputable section
namespace BerryTabor.Toroidal.Windows

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff Classical

variable {J K : Type} [Fintype J] [Fintype K] {d : ℕ}

def control (z : Finset (Label d) × ℝ) (k : Label d) : ℝ :=
  if k ∈ z.1 then z.2 else 2

def fineFilter (d : ℕ) := (atTop : Filter (Finset (Label d))) ×ˢ (𝓝[>] (0:ℝ))

theorem control_small {G : Label d → ℝ} (hG : Summable G) (hg : ∀ k, 0 ≤ G k) :
    Tendsto (fun z => ∑' k, control z k * G k) (fineFilter d) (𝓝 0) := by
  have ha : Tendsto Prod.fst (fineFilter d) atTop := tendsto_fst
  have hb : Tendsto Prod.snd (fineFilter d) (𝓝[>] (0:ℝ)) := tendsto_snd
  have he (k : Label d) : Tendsto (fun z => control z k * G k) (fineFilter d) (𝓝 0) := by
    have hc := (hb.mono_right nhdsWithin_le_nhds).mul_const (G k)
    rw [zero_mul] at hc
    apply hc.congr'
    filter_upwards [ha.eventually (eventually_ge_atTop {k})] with z hz
    rw [control,ite_eq_left (show k ∈ z.1 from hz (Finset.mem_singleton_self _))]
  rw [← tsum_zero (β := Label d) (α := ℝ)]
  apply tendsto_tsum_of_dominated_convergence (hG.mul_left 2) he
  filter_upwards [hb.eventually self_mem_nhdsWithin,
    hb.eventually (nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<2)))]
    with z (hz : 0 < z.2) (hz' : z.2 < 2)
  intro k
  have hl : 0 ≤ control z k := by unfold control; split <;> positivity
  have hm : control z k ≤ 2 := by unfold control; split <;> linarith
  rw [Real.norm_of_nonneg (mul_nonneg hl (hg _))]
  exact mul_le_mul_of_nonneg_right hm (hg _)

def Oscillation (B : Windows d K) (w : Label d → ℝ) :=
  ∀ j t, (B.cut j).val t ≠ 0 → ∀ k, ‖mFourier k t - mFourier k (B.center j)‖ ≤ w k

theorem exists_control {G : J → Label d → ℝ} (hG : ∀ i, Summable (G i))
    (hg : ∀ i k, 0 ≤ G i k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (I : Type) (_ : Fintype I) (B : Windows d I) (w : Label d → ℝ),
      (∀ k, 0 ≤ w k) ∧ B.Oscillation w ∧
      ∀ i, Summable (fun k => w k * G i k) ∧ (∑' k, w k * G i k) ≤ δ := by
  have hb : Tendsto Prod.snd (fineFilter d) (𝓝[>] (0:ℝ)) := tendsto_snd
  have h := eventually_all.mpr fun i => (control_small (hG i) (hg i)).eventually
    (gt_mem_nhds hδ)
  have hz : ∀ᶠ z in fineFilter d, 0 < z.2 ∧ z.2 < 2 :=
    (hb.eventually self_mem_nhdsWithin).and
      (hb.eventually (nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<2))))
  have : NeBot (fineFilter d) := by unfold fineFilter; infer_instance
  obtain ⟨z,hu,hp,ht⟩ := (h.and hz).exists
  obtain ⟨I,_,B,hB⟩ := exists_fine z.1 hp
  have hn (k) : 0 ≤ control z k := by unfold control; split <;> positivity
  refine ⟨I,_,B,control z,hn,?_,fun i => ⟨?_,(hu i).le⟩⟩
  · intro j t hj k
    unfold control
    split_ifs with hk
    · exact hB j t hj k hk
    refine (norm_sub_le _ _).trans ?_
    rw [Angular.unit_norm,Angular.unit_norm]
    norm_num
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hn _) (hg i _)) ?_
    ((hG i).mul_left 2)
  intro k
  exact mul_le_mul_of_nonneg_right (by unfold control; split <;> linarith) (hg _ _)

end BerryTabor.Toroidal.Windows
