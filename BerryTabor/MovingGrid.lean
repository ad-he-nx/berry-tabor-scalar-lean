module

public import BerryTabor.BatchLaw

@[expose] public section


/-! # Uniform interpolation for a smooth h-dependent symbol -/
noncomputable section
namespace BerryTabor.Batch.Moving
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Rare.Box.UnitGrid

variable {m d : ℕ} {h : ℝ}

def Smooth (F : ℝ → Fin m → Point d → ℝ) :=
  ∀ k, ContDiff ℝ ∞ fun z : ℝ × Point d => F z.1 k z.2

lemma Smooth.each {F : ℝ → Fin m → Point d → ℝ} (hf : Smooth F)
    (h : ℝ) (i : Fin m) : ContDiff ℝ ∞ (F h i) :=
  (hf i).comp (contDiff_const.prodMk contDiff_id)

lemma motion_h (d : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), dist (meshPoint d h) h ≤ margin d h := by
  filter_upwards [meshPoint_error d,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with h hm hh hu
  change 0 < h at hh
  change h < 1 at hu
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm.1)]
  refine hm.2.trans ?_
  rw [mul_pow,margin]
  exact mul_le_mul (by linarith [show (0:ℝ) < 2^(d+2) by positivity])
    (pow_le_pow_of_le_one hh.le hu.le (by omega)) (by positivity) (by positivity)

def relevel (F G : Fin m → Point d → ℝ) {t : ℝ} {u v : Shift (m*d)}
    (c : Coupling (Batch.grid F h u) (Batch.grid F t v)) :
    Coupling (Batch.grid F h u) (Batch.grid G t v) where
  J := c.J
  finite := inferInstance
  left := c.left
  right := c.right

variable {F : ℝ → Fin m → Point d → ℝ}

def grid (F : ℝ → Fin m → Point d → ℝ) (h : ℝ) := Batch.grid (F h) h
def kept (F : ℝ → Fin m → Point d → ℝ) (h : ℝ) := Batch.kept (F h) h


lemma change (hf : Smooth F) (k : Fin m) :
    ∃ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (_hh : 0 < h) (_hs : Stays d h)
      (u : Shift d) (i : ↥(middle (margin d h) h u)),
      |F h k (point h u i.val) - F (meshPoint d h) k (after h u i.val)| ≤ K*h^(d+1) := by
  obtain ⟨c,hc⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact (Icc (0:ℝ) 1 ×ˢ core (0 : Point d) 1) from isCompact_Icc.prod isCompact_Icc)
    ((hf k).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitz.locallyLipschitzOn
  refine ⟨c * (3 * 2^(d+2) : ℝ),?_⟩
  have ht := meshPoint_tendsto d
  filter_upwards [motion d,motion_h d,ht.eventually self_mem_nhdsWithin,
    ht.eventually (nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)),
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with h hu hv h₁ h₂ h₃
  intro hh hs u i
  have hx := inner_subset (margin_nonneg d hh) (mem_middle.mp i.property)
  rw [← Real.dist_eq,dist_comm,mul_assoc]
  refine (hc.dist_le_mul (meshPoint d h,after h u i.val)
    ⟨⟨le_of_lt h₁,le_of_lt h₂⟩,hs u i.val i.property⟩
    (h,point h u i.val) ⟨⟨hh.le,le_of_lt h₃⟩,hx⟩).trans ?_
  rw [Prod.dist_eq]
  exact mul_le_mul_of_nonneg_left (max_le hv (hu u i.val (mem_all.mpr hx))) c.coe_nonneg


lemma fullRounds (hf : Smooth F) : RoundsTo d (grid F) (grid F) := by
  choose K hK using change hf
  refine ⟨m * 2^d,∑ k, |K k|,by positivity,fun ε hε => ?_⟩
  have ht := meshPoint_tendsto d
  have hl : Tendsto (fun h => m * lossBound d h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (lossBound_tendsto d).const_mul (m:ℝ)
  filter_upwards [eventually_all.mpr hK,self_mem_nhdsWithin,ht.eventually self_mem_nhdsWithin,
    ht.eventually (nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)),eventually_stays d,
    margin_small d,hl.eventually (gt_mem_nhds hε)] with h hk hh hm ht hs hi he
  change 0 < h at hh
  change 0 < meshPoint d h at hm
  change meshPoint d h < 1 at ht
  intro u
  let v := roundShift d (dyadicScale h) u
  let c := fun k => pair (F h k) hh hm hs (shift u k)
  let C := combine (F h) (u := u) (v := v) c
  refine ⟨relevel (F h) (F (meshPoint d h)) C,?_,?_,?_⟩
  · rintro ⟨k,i⟩
    exact (hk k hh hs (shift u k) i).trans (mul_le_mul_of_nonneg_right ((le_abs_self (K k)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (K j)) (Finset.mem_univ k))) (by positivity))
  · change (meshPoint d h)^d * C.defect ≤ ε
    unfold C
    erw [combine_defect (H := F h) (u := u) (v := v) c,Finset.mul_sum]
    apply (Finset.sum_le_sum (fun k _ => loss_upper (F h k) hh hm hs hi (shift u k))).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_lt he

  · have hb (k : Fin m) : (meshPoint d h)^d * (c k).size ≤ 2^d :=
      ((mul_le_mul_of_nonneg_left (c k).size_le_right (pow_nonneg hm.le d)).trans
        (size_upper _ hm _)).trans (pow_le_pow_left₀ (by positivity) (by linarith) d)
    change (meshPoint d h)^d * C.size ≤ _
    unfold C
    erw [combine_size (H := F h) (u := u) (v := v) c,Finset.mul_sum]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hb k)).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])

theorem rounds (hs : Smooth F) : RoundsTo d (grid F) (kept F) := by
  apply (fullRounds hs).of_eventually
  intro ε hε
  open Rare.Box.UnitGrid in
    have ht : Tendsto (fun h => m * ((1+h)^d - (1 - loss d h))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hh : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [add_zero,one_pow,sub_zero,sub_self,mul_zero] using
        (((hh.const_add 1).pow d).sub ((loss_tendsto d).const_sub 1)).const_mul (m:ℝ)
  filter_upwards [Rare.Box.UnitGrid.eventually_ready,ht.eventually (gt_mem_nhds hε)]
    with h r he
  intro u
  refine ⟨⟨retention (F h) r u⟩,?_⟩
  unfold grid kept
  rw [grid_size,kept_size,← Finset.sum_sub_distrib,Finset.mul_sum]
  have hb (k : Fin m) : h^d * ((spectrum (F h k) h (shift u k)).size -
      (Cube.kept (F h k) h (shift u k)).size) ≤
      (1+h)^d - (1 - Rare.Box.UnitGrid.loss d h) := by
    rw [mul_sub]
    exact sub_le_sub (Rare.Box.UnitGrid.size_upper _ r.positive _) (Cube.lower_count _ r _)
  apply (Finset.sum_le_sum (fun k _ => hb k)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_lt he


theorem boundedMass (F : ℝ → Fin m → Point d → ℝ) (s : ℝ → Shift (m*d)) :
    BoundedMass d (fun h => grid F h (s h)) := Batch.boundedMass (F 0) s

end BerryTabor.Batch.Moving
