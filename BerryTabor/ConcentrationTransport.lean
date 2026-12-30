module

public import BerryTabor.ConcentrationInterpolation
public import BerryTabor.MatchingCharts
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section


/-!
# Motion of lattice labels between mesh points

Transport of an action keeps the lattice vector fixed and changes both
the real parameter and the shift. On a bounded action region the motion
is O(h^(d+1)) if the shift moves by O(h^d). Constant shifts are included.
-/

open Filter MeasureTheory Topology

noncomputable section

namespace BerryTabor

theorem meshPoint_le_twice (d : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), meshPoint d h ≤ 2*h := by
  filter_upwards [meshPoint_eventually d,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with h hm h₀ h₁
  apply (shellMesh_subset hm.1).2.trans
  rw [← two_mul_dyadic_succ]
  exact mul_le_mul_of_nonneg_left (dyadicScale_mem h₀ (le_of_lt h₁)).1.le (by norm_num)

theorem mesh_ratio_bound (d : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), |meshPoint d h / h - 1| ≤ 2^(d+2) * h^(d+1) := by
  filter_upwards [meshPoint_error d,self_mem_nhdsWithin] with h hm h₀
  change 0 < h at h₀
  rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div h₀).mpr hm.1)),
    sub_le_iff_le_add,div_le_iff₀ h₀,add_mul,one_mul,mul_assoc,← pow_succ,← mul_pow]
  exact sub_le_iff_le_add.mp hm.2

theorem mesh_ratio_limit (d : ℕ) :
    Tendsto (fun h => meshPoint d h / h) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun h : ℝ => 2^(d+2) * h^(d+1)) := by fun_prop
  have ht : Tendsto (fun h : ℝ => 2^(d+2) * h^(d+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) (mesh_ratio_bound d)

namespace Matching

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A bound along the chosen interpolation mesh. -/
def SlowShift (d : ℕ) (θ : ℝ → J → V) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ j, ‖θ (meshPoint d h) j - θ h j‖ ≤ B * h^d

omit [InnerProductSpace ℝ V] in
theorem SlowShift.const (d : ℕ) (θ : J → V) : SlowShift d (fun _ => θ) :=
  ⟨0,le_rfl,Eventually.of_forall fun _ _ => by simp⟩

def transport (d : ℕ) (θ : ℝ → J → V) (j : J) (h : ℝ) (x : V) :=
  (meshPoint d h / h) • x + meshPoint d h • (θ (meshPoint d h) j - θ h j)

theorem transport_site (L : Submodule ℤ V) (d : ℕ) (θ : ℝ → J → V) (j : J)
    {h : ℝ} (hh : 0 < h) (m : L) :
    transport d θ j h (site L h (θ h j) m) =
      site L (meshPoint d h) (θ (meshPoint d h) j) m := by
  rw [transport,site,site,smul_smul,div_mul_cancel₀ _ hh.ne',← smul_add]
  congr 1
  abel

variable {d : ℕ} {θ : ℝ → J → V}

theorem SlowShift.bound (hs : SlowShift d θ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j x, ‖x‖ ≤ R →
      ‖transport d θ j h x - x‖ ≤ C * h^(d+1) := by
  obtain ⟨B,hB,hb⟩ := hs
  refine ⟨2^(d+2)*R + 2*B,by positivity,?_⟩
  filter_upwards [hb,mesh_ratio_bound d,meshPoint_le_twice d,
    meshPoint_error d,self_mem_nhdsWithin] with h ht hr hm hl hh
  change 0 < h at hh
  intro j x hx
  unfold transport
  rw [add_sub_right_comm,show (meshPoint d h / h) • x - x = (meshPoint d h / h - 1) • x by
    rw [sub_smul,one_smul]]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_of_nonneg (hh.le.trans hl.1)]
  apply (add_le_add (mul_le_mul hr hx (norm_nonneg _) (by positivity))
    (mul_le_mul hm (ht j) (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

theorem SlowShift.tendsto (hs : SlowShift d θ) (j : J) {x : V} {y : ℝ → V}
    (hy : Tendsto y (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun h => transport d θ j h (y h)) (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨C,hC,hb⟩ := hs.bound (show 0 ≤ ‖x‖ + 1 by positivity)
  have hc : Continuous (fun h : ℝ => C * h^(d+1)) := by fun_prop
  have ht : Tendsto (fun h : ℝ => C * h^(d+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz : Tendsto (fun h => transport d θ j h (y h) - y h) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hb,hy.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))] with h hh h'
    exact hh j _ (le_of_lt h')
  simpa only [sub_add_cancel,zero_add] using hz.add hy

end Matching
end BerryTabor
