module

public import BerryTabor.ConcentrationClassicalBound

@[expose] public section


/-!
# A uniform relative operator bound on a classical symbol remainder
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.Prescription

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (GrowingLower Controlled)
open SmoothLower (Weight Wave)
open scoped ContDiff

variable {d k : ℕ} {H : Batch.FunctionSpace d}

def relativeError (W : Weight H) (r : AngularFamily d) (h : ℝ) :
    Modes Unit (Space d) (lattice d) :=
  fun j x q => (W.f (x-(h/2) • (q:Space d)))⁻¹ • modes (r h) j x q

variable {W : Weight H} {r : AngularFamily d}

theorem ErrorBounds.dominated (hr : ErrorBounds W r) :
    ∃ B : lattice d → ℝ, Summable B ∧ (∀ q, 0 ≤ B q) ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ q j x, ‖relativeError W r h j x q‖ ≤ B q := by
  obtain ⟨K,D,hD,hd⟩ := W.ratio_bound
  let p := Module.finrank ℤ (lattice d) + 1
  obtain ⟨C,hC,hc⟩ := hr.decay (K+p)
  refine ⟨fun q => C*D * ((1+‖q‖)^p)⁻¹,
    (RapidModes.summable_weight (lattice d) (Nat.lt_succ_self _)).mul_left _,
    fun q => by positivity,?_⟩
  filter_upwards [hc,RapidModes.GrowingLower.small] with h hh hm
  intro q j x
  let z := x-(h/2) • (q:Space d)
  have he : W.f x ≤ D * (1+‖q‖)^K * W.f z :=
    (div_le_iff₀ (W.positive z)).mp (hd h hm x q)
  change ‖(W.f z)⁻¹ • modes (r h) j x q‖ ≤ _
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr (W.positive z)).le,mul_assoc,inv_mul_le_iff₀ (W.positive z)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+‖q‖)^K)
  rw [mul_left_comm,← pow_add]
  exact ((hh j x q).trans (mul_le_mul_of_nonneg_left he hC)).trans (le_of_eq (by ring))

theorem ErrorBounds.controlled (hr : ErrorBounds W r) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Controlled (relativeError W r h) := by
  obtain ⟨B,hB,hB',hb⟩ := hr.dominated
  exact hb.mono fun _ hh => ⟨B,hB,hB',hh⟩

theorem ErrorBounds.remainder (hr : ErrorBounds W r) (θ : Offset d) :
    Remainder (order d) (fun h => h^(order d) • quant θ h (relativeError W r h)) := by
  obtain ⟨B,hB,hB',hb⟩ := hr.dominated
  refine ⟨∑' q, B q,tsum_nonneg hB',?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  have he (q : lattice d) : ‖wave θ h q (mode (relativeError W r h) q)‖ ≤ B q :=
    wave_norm_le θ h q (hB' q) (hh q)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hB
  have hn := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum he hB)
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

def expansion (A : Prescription d k) (W : Weight H) (hg : A.Growth W)
    (r : AngularFamily d) (θ : Offset d) (h : ℝ) : Operator d :=
  (A.elliptic W hg).coupling θ h + h^(order d) • quant θ h (relativeError W r h)

theorem negligible (A : Prescription d k) (hg : A.Growth W) (hr : ErrorBounds W r)
    (θ : Offset d) :
    Tendsto (fun h => ‖A.expansion W hg r θ h - (A.elliptic W hg).coupling θ h‖ / h^d)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simp only [expansion,add_sub_cancel_left]
  exact small_tail ((hr.remainder θ).weaken (by unfold order; omega : d+1 ≤ order d))

end BerryTabor.Toroidal.Angular.Prescription
