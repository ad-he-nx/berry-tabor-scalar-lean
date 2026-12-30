module

public import BerryTabor.ConcentrationTaylorLaw

@[expose] public section


/-!
# Automatic angular bounds under compact action support

A common compact support over bounded h intervals can be imposed after
evaluating at H. It is also sufficient to impose the support condition
on the action coordinate of the rule itself, uniformly in its jet inputs.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.SmoothLower

open Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point)
open scoped ContDiff

variable {n d k : ℕ}

/-- The compact set is allowed to grow with the h interval. -/
def Supported (A : SmoothLower d k) (H : Batch.FunctionSpace d) :=
  ∀ M : ℝ, ∃ K : Set (Space d), IsCompact K ∧ ∀ h : ℝ, |h| < M →
    ∀ x ∉ K, ∀ t, A.val h (jet k (lift H.val) () x) t = 0

def Compact (A : SmoothLower d k) :=
  ∀ M : ℝ, ∃ K : Set (Space d), IsCompact K ∧ ∀ h : ℝ, |h| < M →
    ∀ z : Input d k, z.1 ∉ K → ∀ t, A.val h z t = 0

theorem Compact.supported {A : SmoothLower d k} (ha : A.Compact) (H : Batch.FunctionSpace d) :
    A.Supported H := by
  intro M
  obtain ⟨K,hK,hv⟩ := ha M
  exact ⟨K,hK,fun h hh x hx t => hv h hh _ hx t⟩

theorem Supported.bounds {A : SmoothLower d k} {H : Batch.FunctionSpace d}
    (hs : A.Supported H) : A.Bounds H := by
  intro i N M
  let β : ContDiffBump (0:ℝ) := ⟨|M|+1,|M|+2,by positivity,by linarith⟩
  let f (z : ℝ × Space d) (t : Angle d) := β z.1 * A.eval H i z.1 z.2 t
  have hf : Regular f := by
    constructor
    · exact (β.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
        ((A.eval_smooth H i).comp ((contDiff_fst.comp contDiff_fst).prodMk
          ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
    obtain ⟨K,hK,hv⟩ := hs (|M|+3)
    refine ⟨tsupport β ×ˢ K,β.hasCompactSupport.prod hK,?_⟩
    rintro ⟨h,x⟩ hx t
    by_cases hz : β h = 0
    · simp [f,hz]
    have hn : h ∈ tsupport β := subset_tsupport β hz
    have hh : |h| < |M|+3 := by
      have h' : h ∈ Metric.ball (0:ℝ) β.rOut := by
        rw [← β.support_eq]
        exact hz
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h'
      exact lt_trans h' (show |M|+2 < |M|+3 by linarith)
    have he : (fun s => A.val s (jet k (lift H.val) () x) t) =ᶠ[𝓝 h] 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hh)] with s h'
      exact hv s h' x (fun h => hx ⟨hn,h⟩) t
    simp only [f,eval,rate,he.iteratedDeriv_eq i,iteratedDeriv_const_zero,mul_zero]
  obtain ⟨C,hC,hb⟩ := hf.angular_bound N
  refine ⟨C,hC,fun h hh x y => ?_⟩
  have he : β h = 1 := by
    apply β.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    exact hh.trans (show M ≤ |M|+1 from (le_abs_self M).trans (by linarith))
  have hg : f (h,x) = A.eval H i h x := by funext t; simp [f,he]
  simpa only [hg] using hb (h,x) y

/-- No additional angular bounds on H are needed when A has compact
action support uniformly in its jet inputs, locally in h. -/
theorem compact_poisson {W : Set (Point (n+2))} (A : SmoothLower (n+2) k) (ha : A.Compact)
    (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
      ((∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t)) → ∀ a b
        (V : PhaseWindow volume H.val a b), H.val ⁻¹' Icc a b ⊆ W →
        ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset (n+2),
          (∀ h, IsSelfAdjoint (A.physical H θ h)) ∧
          (∀ h, h ≠ 0 → Nonempty (DiscreteBasis (A.physical H θ h))) ∧
          (∃ X : ℝ → Spectrum, ∀ h, h ≠ 0 →
            Enumerates (A.physical H θ h) (Icc a b) (X h)) ∧

          ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0,
            Enumerates (A.physical H θ h) (Icc a b) (Y h)) →
            Tendsto (fun h => V.absoluteLaw hν (Y h) (h^(n+2)))
              (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))) := by
  obtain ⟨D,hD,he,hk⟩ := A.prevalent hW
  refine ⟨D,hD,fun H hH => ⟨(he H hH).1,?_⟩,hk⟩
  intro hf a b V hw
  obtain ⟨hν,hl⟩ := (he H hH).2 (ha.supported H).bounds hf a b V hw
  exact ⟨hν,fun θ => (hl θ).1⟩

end BerryTabor.Toroidal.Angular.SmoothLower
