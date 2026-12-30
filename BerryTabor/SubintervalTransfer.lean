module

public import BerryTabor.SubintervalLaw

@[expose] public section


/-! # The process on a subwindow may retain every level in the original window -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology Toroidal
open scoped ENNReal Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H F : ℝ → ℝ}
    {a b c e u v : ℝ} {Y : ℝ → Spectrum} {d : ℕ}

theorem Counting.of_weak {P : ℝ → ProbabilityMeasure Counting} {ν : ProbabilityMeasure Counting}
    (h : Tendsto P (𝓝[>] (0:ℝ)) (𝓝 ν)) :
    Counting.Converges P (𝓝[>] (0:ℝ)) ν := by
  intro p
  let f : BoundedContinuousFunction Counting ℝ := ⟨⟨fun m => m.lap p,Counting.continuous_lap p⟩,1,by
    intro m n
    change dist (m.lap p) (n.lap p) ≤ 1
    rw [Real.dist_eq]
    have hm : m.lap p ∈ Icc (0:ℝ) 1 := (m.embed p).property
    have hn : n.lap p ∈ Icc (0:ℝ) 1 := (n.embed p).property
    exact abs_le.mpr ⟨by linarith [hm.1,hn.2],by linarith [hm.2,hn.1]⟩⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  change Tendsto (fun u => Counting.W (P u) (Counting.coord p))
    _ (𝓝 (Counting.W ν (Counting.coord p))) at ht
  exact ht

theorem portion_transfer (hd : 0 < d) {F : ℝ → ℝ} (hf : MonotoneOn F (Icc a b))
    (hc : c ∈ Icc a b) (he : e ∈ Icc a b) (hu : F c < F e)
    (hY : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, (Y h).level i ∈ Icc a b)
    (hp : Tendsto (fun h => intervalLaw F hu ((Y h).portion (Icc c e)) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) :
    Tendsto (fun h => intervalLaw F hu (Y h) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  have := Poisson.law_inner
  apply Counting.Converges.weak Poisson.law Poisson.process_continuous
  intro p
  simpa only [zero_add,sub_add_cancel,Poisson.unitLaw] using
    (portion_average hd hf hc he hu hY p).add (Counting.of_weak hp p)

end BerryTabor
