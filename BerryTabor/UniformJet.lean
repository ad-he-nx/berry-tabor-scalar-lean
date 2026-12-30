module

public import BerryTabor.RarePolarMatrix
public import BerryTabor.RarePolarSupport

@[expose] public section


/-!
# From a scalar uniform expansion to a summable angular expansion

On a fixed band of physical frequencies the stationary-phase bound
is scalar. Outside that band the input has vanished and smoothness
of the angular coefficients supplies the missing powers of h.
-/
noncomputable section
namespace BerryTabor.Polar
open Filter Topology MeasureTheory Symbol IntegralActions Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)

variable {d K N : ℕ} {θ : Offset d} {s : Series d}

abbrev loss (d : ℕ) := Module.finrank ℤ (lattice d) + 1

def complexEntry (N : ℕ) (θ : Offset d) (s : Series d) (h : ℝ) (z w : Label d) : ℂ :=
  ∑ i ∈ Finset.range N, (h:ℂ)^i *
    s i () (mid θ h (integerAction d w) () (integerAction d z)) (integerAction d w)

def UniformJet (K : ℕ) (θ : Offset d) (X : ℝ → Label d → Label d → ℂ)
    (s : Series d) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
    ‖X h z w - complexEntry (K + loss d) θ s h z w‖ ≤ C*h^(K + loss d)

def Banded (X : ℝ → Label d → Label d → ℂ) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
    R < h*‖integerAction d w‖ → X h z w = 0

def ModeEstimate (K : ℕ) (θ : Offset d) (X : ℝ → Label d → Label d → ℂ)
    (s : Series d) : Prop :=
  ∃ B : Label d → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
      ‖X h z w - complexEntry K θ s h z w‖ ≤ B w * h^K

theorem entry_decay (θ : Offset d) (hs : ∀ i < N, RapidModes (s i)) (K : ℕ) :
    ∃ B : Label d → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧
      ∀ h : ℝ, 0 < h → h < 1 → ∀ z w : Label d,
        ‖complexEntry N θ s h z w‖ * (1+‖integerAction d w‖)^K ≤ B w := by
  induction N with
  | zero =>
    exact ⟨fun _ => 0,summable_zero,fun _ => le_rfl,fun _ _ _ _ _ => by simp [complexEntry]⟩
  | succ n ih =>
    obtain ⟨B,hB,hb,hr⟩ := ih (fun i hi => hs i (by omega))
    obtain ⟨C,hC,hc,hc'⟩ := (hs n (by omega)).dominated 0 K
    refine ⟨fun w => B w + C (integerAction d w),
      hB.add ((integerAction d).summable_iff.mpr hC),
      fun w => add_nonneg (hb _) (hc _),fun h hp hl z w => ?_⟩
    have hu := hc' (integerAction d w) () (mid θ h (integerAction d w) () (integerAction d z))
    rw [norm_iteratedFDeriv_zero,mode] at hu
    rw [complexEntry,Finset.sum_range_succ]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
    refine add_le_add (hr h hp hl z w) (le_trans ?_ hu)
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hp.le hl.le)) (by positivity)

variable {X : ℝ → Label d → Label d → ℂ}

/-- The high-order entry has summable error at the requested lower order. -/
theorem UniformJet.estimate (hx : UniformJet K θ X s) (hX : Banded X)
    (hs : ∀ i < K + loss d, RapidModes (s i)) : ModeEstimate K θ X s := by
  obtain ⟨R,hR,hr⟩ := hX
  obtain ⟨C,hC,hc⟩ := hx
  obtain ⟨B,hB,hb,ht⟩ := entry_decay θ hs K
  let L : Label d → ℝ := fun w => ((1+‖integerAction d w‖)^loss d)⁻¹
  have hL : Summable L := (integerAction d).summable_iff.mpr
    (RapidModes.summable_weight (lattice d) (Nat.lt_succ_self _))
  let D := C * (1+R+1)^loss d
  have hD : 0 ≤ D := by unfold D; positivity
  have hmain : ∃ W : Label d → ℝ, Summable W ∧ (∀ w, 0 ≤ W w) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
        ‖X h z w - complexEntry (K+loss d) θ s h z w‖ ≤ W w * h^K := by
    refine ⟨fun w => D*L w+B w,(hL.mul_left _).add hB,fun w => add_nonneg
      (mul_nonneg hD (by unfold L; positivity)) (hb w),?_⟩
    filter_upwards [hr,hc,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with h hband he (hp : 0 < h) (hl : h < 1) z w
    have hn : 0 ≤ D*L w := mul_nonneg hD (by unfold L; positivity)
    rw [add_mul]
    by_cases hw : h*‖integerAction d w‖ ≤ R+1
    · refine (he z w).trans (le_add_of_le_of_nonneg ?_ (mul_nonneg (hb _) (by positivity)))
      have hv : h^loss d ≤ (1+R+1)^loss d * L w := by
        unfold L
        rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [pow_add]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ h^K))
        hC).trans_eq (by unfold D; ring)
    rw [hband z w (by linarith),zero_sub,norm_neg]
    refine le_add_of_nonneg_of_le (mul_nonneg hn (by positivity)) ?_
    have he' := mul_le_mul_of_nonneg_right (ht h hp hl z w) (pow_nonneg hp.le K)
    rw [mul_assoc,← mul_pow] at he'
    exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith))).trans he'
  suffices hh : ∀ j : ℕ, j ≤ loss d →
      (∃ W : Label d → ℝ, Summable W ∧ (∀ w, 0 ≤ W w) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
        ‖X h z w - complexEntry (K+j) θ s h z w‖ ≤ W w * h^K) → ModeEstimate K θ X s from
      hh _ le_rfl hmain
  intro j
  induction j with
  | zero => exact fun _ h => h
  | succ j ih =>
    intro hj h
    obtain ⟨B,hB,hb,hE⟩ := h
    obtain ⟨T,hT,ht',ht''⟩ := (hs (K+j) (by omega)).controlled
    refine ih (by omega) ⟨fun w => B w + T (integerAction d w),
      hB.add ((integerAction d).summable_iff.mpr hT),fun w => add_nonneg (hb _) (ht' _),?_⟩
    filter_upwards [hE,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with h he (hp : 0 < h) (hl : h < 1) z w
    have hh := he z w
    rw [Nat.add_succ,complexEntry,Finset.sum_range_succ,← sub_sub] at hh
    have hu := ht'' (integerAction d w) () (mid θ h (integerAction d w) () (integerAction d z))
    rw [complexEntry,add_mul]
    refine (norm_le_norm_sub_add _ ((h : ℂ)^(K+j) *
      s (K+j) () (mid θ h (integerAction d w) () (integerAction d z)) (integerAction d w))).trans
      (add_le_add hh ?_)
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le,mul_comm]
    exact mul_le_mul hu (pow_le_pow_of_le_one hp.le hl.le (by omega)) (by positivity) (ht' _)

end BerryTabor.Polar
