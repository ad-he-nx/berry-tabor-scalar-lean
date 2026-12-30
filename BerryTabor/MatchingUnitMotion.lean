module

public import BerryTabor.MatchingUnitCount
public import BerryTabor.ConcentrationTransport

@[expose] public section


/-!
# Matched labels at adjacent parameter meshes

Keep the integer label fixed under the simultaneous rounding of h and
the shift, and use the explicit motion bound to keep an inner cube.
-/

noncomputable section

namespace BerryTabor.Rare.Box.UnitGrid

open MeasureTheory Set Topology Filter

variable {d : ℕ} {h : ℝ}

def nextShift (h : ℝ) (u : Shift d) := roundShift d (dyadicScale h) u

def after (h : ℝ) (u : Shift d) (i : I d h) : Point d :=
  site (fun k => (nextShift h u k : ℝ)) (meshPoint d h) i.val

def margin (d : ℕ) (h : ℝ) := 3 * 2^(d+2) * h^(d+1)

lemma margin_nonneg (d : ℕ) (hh : 0 < h) : 0 ≤ margin d h := by unfold margin; positivity

theorem margin_small (d : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ 1 - 2*margin d h := by
  have hc : Continuous (fun h => h + 2 * margin d h) := by unfold margin; fun_prop
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [hl.eventually (gt_mem_nhds (show (0:ℝ)+2*margin d 0 < 1 by
    simp [margin]))] with h hh
  exact le_sub_iff_add_le.mpr (le_of_lt hh)

theorem motion (d : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ u : Shift d, ∀ i ∈ all h u, dist (after h u i) (point h u i) ≤ margin d h := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    meshPoint_le_twice d, meshPoint_error d, mesh_ratio_bound d] with h h₀ h₁ h₂ hm hr
  change 0 < h at h₀
  change h < 1 at h₁
  intro u i hi
  have hx := mem_all.mp hi
  refine (dist_pi_le_iff (margin_nonneg d h₀)).mpr ?_
  intro k
  have hu : |(nextShift h u k : ℝ) - u k| ≤ 2^(d+2) * h^d := by
    apply (roundShift_error d u (dyadicScale_mem h₀ h₁.le) k).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h₀.le h₁.le (Nat.le_add_right _ _)) (by positivity)
  have he : after h u i k - point h u i k =
      (meshPoint d h / h - 1) * point h u i k + meshPoint d h * ((nextShift h u k : ℝ) - u k) := by
    unfold after point site
    field_simp
    ring
  have hz : |point h u i k| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ point h u i k from hx.1 k)]
    simpa [shift] using hx.2 k
  rw [Real.dist_eq, he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (h₀.le.trans hm.1)]
  apply (add_le_add (mul_le_mul hr hz (abs_nonneg _) (by positivity))
    (mul_le_mul h₂ hu (abs_nonneg _) (by positivity))).trans
  exact le_of_eq (by unfold margin; ring)

def Stays (d : ℕ) (h : ℝ) : Prop :=
  ∀ u : Shift d, ∀ i ∈ middle (margin d h) h u, after h u i ∈ core 0 1

theorem eventually_stays (d : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ), Stays d h := by
  filter_upwards [motion d,self_mem_nhdsWithin] with h hm hh
  intro u i hi
  have hx := mem_middle.mp hi
  obtain ⟨hl,hu⟩ := mem_inner.mp hx
  have hb := hm u i (mem_all.mpr (inner_subset (margin_nonneg d hh) hx))
  constructor <;> intro k <;>
    have h₁ := (dist_pi_le_iff (margin_nonneg d hh)).mp hb k <;>
    rw [Real.dist_eq, abs_le] at h₁ <;>
    simp only [shift,Pi.zero_apply,zero_add] <;> linarith only [h₁.1,h₁.2,hl k,hu k]

def pair (H : Point d → ℝ) (hh : 0 < h) (hm : 0 < meshPoint d h)
    (hs : Stays d h) (u : Shift d) :
    Coupling (spectrum H h u) (spectrum H (meshPoint d h) (nextShift h u)) where
  J := ↥(middle (margin d h) h u)
  finite := inferInstance
  left :=
    { toFun := fun i => ⟨i.val, mem_all.mpr
        (inner_subset (margin_nonneg d hh) (mem_middle.mp i.property))⟩
      inj' := fun _ _ he => Subtype.ext (congrArg (fun z : ↥(all h u) => z.val) he) }
  right :=
    { toFun := fun i => ⟨⟨i.val.val,menu hm (hs u i.val i.property)⟩,
          mem_all.mpr (hs u i.val i.property)⟩
      inj' := fun _ _ he => Subtype.ext (Subtype.ext (congrArg
        (fun z : ↥(all (meshPoint d h) (nextShift h u)) => z.val.val) he)) }

theorem pair_close {H : Point d → ℝ} (hf : ContDiff ℝ 1 H) :
    ∃ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (hh : 0 < h) (hm : 0 < meshPoint d h)
      (hs : Stays d h) (u : Shift d), (pair H hh hm hs u).Close (K * h^(d+1)) := by
  obtain ⟨c,hc⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact (core (0 : Point d) 1) from isCompact_Icc) hf.locallyLipschitz.locallyLipschitzOn
  refine ⟨c * (3 * 2^(d+2) : ℝ), ?_⟩
  filter_upwards [motion d] with h hu
  intro hh hm hs u i
  change |H (point h u i.val) - H (after h u i.val)| ≤ _
  have hx := inner_subset (margin_nonneg d hh) (mem_middle.mp i.property)
  rw [← Real.dist_eq,dist_comm,mul_assoc]
  exact (hc.dist_le_mul _ (hs u i.val i.property) _ hx).trans
    (mul_le_mul_of_nonneg_left (hu u i.val (mem_all.mpr hx)) c.coe_nonneg)

end BerryTabor.Rare.Box.UnitGrid
