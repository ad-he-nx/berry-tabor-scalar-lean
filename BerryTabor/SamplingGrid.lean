module

public import BerryTabor.SamplingOrder

@[expose] public section


/-!
# Detecting all orders on a moving lattice

First differences along lattice vectors give periodicity of the first
potentially nonzero profile. The profile is bounded on a fundamental
domain, so is constant.
-/
noncomputable section
namespace BerryTabor.Sampling
open Set Filter Topology IntegralActions Toroidal
open scoped ContDiff
variable {d n : ℕ} {x : Space d} {f g : ℝ × Space d → ℂ}

variable {r : ℝ → Space d}

def Small (r : ℝ → Space d) (x : Space d) (n : ℕ) (f : ℝ × Space d → ℂ) : Prop :=
  ∀ k : lattice d, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ‖f (h,x+h • (r h + (k : Space d)))‖ ≤ B * h^n

def Bounded (r : ℝ → Space d) : Prop :=
  ∃ K : Set (Space d), IsCompact K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), r h ∈ K

theorem Small.weaken (hs : Small r x (n+1) f) : Small r x n f := by
  intro k
  obtain ⟨B,hB,hb⟩ := hs k
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h hh (hp : 0 < h) (hl : h < 1)
  exact hh.trans (mul_le_mul_of_nonneg_left
    (by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hl.le) hB)

theorem Small.delta (hs : Small r x (n+1) f) (k : lattice d)
    (he : ∀ h y, f (h,y+h • (k:Space d)) - f (h,y) = (h:ℂ)*g (h,y)) :
    Small r x n g := by
  intro l
  obtain ⟨B,hB,hb⟩ := hs (l+k)
  obtain ⟨C,hC,hc⟩ := hs l
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hb,hc,self_mem_nhdsWithin] with h hh ht (hp : 0 < h)
  apply le_of_mul_le_mul_left _ hp
  conv_lhs => lhs; rw [← Complex.norm_of_nonneg hp.le]
  rw [← norm_mul,← he,add_assoc,← smul_add,add_assoc]
  rw [Submodule.coe_add] at hh
  exact (norm_sub_le _ _).trans ((add_le_add hh ht).trans_eq (by ring))

theorem expanded_difference (he : Expanded x n f g) (hg : ContDiff ℝ ∞ g)
    {v : Space d} {b c : ℝ × Space d → ℂ} (hc : ContDiff ℝ ∞ c)
    (hb : ∀ h y, f (h,y+h • v) - f (h,y) = (h:ℂ)*b (h,y))
    (ht : Expanded x n b c) (z : Space d) : g (0,z+v) = g (0,z) := by
  have hh : (fun h => g (h,z+v)-g (h,z)) =ᶠ[𝓝[>] (0:ℝ)] fun h => (h:ℂ)*c (h,z) := by
    filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
    apply mul_left_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hp.ne'))
    rw [mul_sub,← he h hp,← he h hp,smul_add,← add_assoc,hb,ht h hp]
    ring
  have h₁ : Continuous (fun h => g (h,z+v)-g (h,z)) := by fun_prop
  have h₂ : Continuous (fun h : ℝ => (h:ℂ)*c (h,z)) := by fun_prop
  have hd := tendsto_nhds_unique
    (((h₁.tendsto 0).mono_left nhdsWithin_le_nhds).congr' hh)
    ((h₂.tendsto 0).mono_left nhdsWithin_le_nhds)
  simpa [sub_eq_zero] using hd

theorem periodic_bounded (hg : ContDiff ℝ ∞ g)
    (hp : ∀ k : lattice d, ∀ z, g (0,z+(k:Space d)) = g (0,z)) :
    ∃ B : ℝ, ∀ z, ‖g (0,z)‖ ≤ B := by
  obtain ⟨R,hR⟩ := mid_near (J := Unit) (lattice d)
  have hc : Continuous (fun z => ‖g (0,z)‖) := by fun_prop
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Space d) R).bddAbove_image hc.continuousOn
  refine ⟨B,fun z => ?_⟩
  obtain ⟨k,hk⟩ := hR zero_lt_one 0 0 () z
  have ht : z + ((-k:lattice d):Space d) ∈ Metric.closedBall (0:Space d) R := by
    simp only [Metric.mem_closedBall,dist_zero_right,Submodule.coe_neg,← sub_eq_add_neg]
    rw [norm_sub_rev]
    simpa [mid] using hk
  rw [← hp (-k) z]
  exact hB (mem_image_of_mem _ ht)

end BerryTabor.Sampling
