module

public import BerryTabor.RarePhaseCanonical

@[expose] public section


/-!
# Compactly translated Fourier syntheses

Cut off the displacement h k itself before shifting a column. This
retains smoothness at h = 0 and the exact principal angular profile,
while keeping all translated supports inside an arbitrarily small
collar of the original support.
-/
noncomputable section
namespace BerryTabor.PhaseShift
open Set Filter Topology MeasureTheory IntegralActions Symbol Toroidal
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {D : Set (Space d)} {φ : E × Space d → ℝ} {a : Arg E d → ℂ}
    {ψ : Space d → ℂ}

def cutShift (φ : E × Space d → ℝ) (a : Arg E d → ℂ) (b : Polar.Factor D)
    (ψ : Space d → ℂ) (p : Arg E d) :=
  ∑' k : lattice d, ψ (p.1 • (k:Space d)) * summand φ a b k p

theorem cutShift_zero (φ : E × Space d → ℝ) (a : Arg E d → ℂ)
    (b : Polar.Factor D) (hψ : ψ 0 = 1) (u : E) (ξ : Space d) :
    cutShift φ a b ψ (0,u,ξ) = shifted φ a b (0,u,ξ) := by
  simp [cutShift,shifted,hψ]

theorem cutShift_smooth [FiniteDimensional ℝ E] (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (b : Polar.Factor D) (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (cutShift φ a b ψ) := by
  let g (k : lattice d) : Arg E d →L[ℝ] Space d :=
    (ContinuousLinearMap.fst ℝ ℝ _).smulRight (k:Space d)
  have hg (k : lattice d) : ‖g k‖ ≤ 1 + ‖k‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖x.1 • (k:Space d)‖ ≤ _
    rw [norm_smul,mul_comm]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (norm_fst_le x) (norm_nonneg _)
      (by positivity)
  have hh : Fast (fun k (x : Arg E d) => ψ (g k x) * summand φ a b k x) := by
    apply (summand_fast hφ ha hc b).mul (fun k => hψ.comp (g k).contDiff)
    intro n
    obtain ⟨B,hB,hb⟩ := derivative_bound hψ hk n
    refine ⟨B,hB,fun k x => ?_⟩
    exact (compose_bound (g k) hψ n x).trans
      (mul_le_mul (hb n le_rfl _) (pow_le_pow_left₀ (norm_nonneg _) (hg k) n)
        (by positivity) hB)
  exact hh.tsum

def translateBack (w : Long E d) : Arg E d := (w.1.1,w.1.2.1,w.1.2.2-w.2)

theorem cutShift_support (φ : E × Space d → ℝ) (hc : HasCompactSupport a)
    (b : Polar.Factor D) (hk : HasCompactSupport ψ) :
    tsupport (cutShift φ a b ψ) ⊆ translateBack '' (tsupport a ×ˢ tsupport ψ) := by
  apply closure_minimal _ ((hc.prod hk).image (show Continuous translateBack by
    unfold translateBack; fun_prop)).isClosed
  intro p hp
  by_contra hn
  apply hp
  unfold cutShift
  refine (tsum_congr (g := fun _ => 0) fun k => ?_).trans tsum_zero
  by_cases h : ψ (p.1 • (k : Space d)) = 0
  · rw [h,zero_mul]
  have hv : a (source (slide k p)) = 0 := by
    by_contra h'
    apply hn
    refine ⟨(source (slide k p),p.1 • (k:Space d)),⟨subset_closure h',subset_closure h⟩,?_⟩
    change (p.1,p.2.1,p.2.2+p.1 • (k:Space d)-p.1 • (k:Space d)) = p
    rw [add_sub_cancel_right]
  rw [summand,hv,zero_mul,mul_zero,mul_zero]

theorem cutShift_compact (φ : E × Space d → ℝ) (hc : HasCompactSupport a)
    (b : Polar.Factor D) (hk : HasCompactSupport ψ) :
    HasCompactSupport (cutShift φ a b ψ) :=
  ((hc.prod hk).image (show Continuous translateBack by unfold translateBack; fun_prop)).of_isClosed_subset
    (isClosed_tsupport _) (cutShift_support φ hc b hk)

end BerryTabor.PhaseShift
