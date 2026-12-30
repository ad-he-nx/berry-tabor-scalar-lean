module

public import BerryTabor.DivisionGapCover

public import Mathlib.Topology.UrysohnsLemma

@[expose] public section


/-! # Continuous Laplace approximations to interval avoidance -/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}

variable {δ : ℝ} {p : Test}

theorem plateau (hab : a < b) (huv : u < v)
    (hd : 0 < δ) (hl : δ < 1) :
    ∃ p : Test, (∀ x ∈ Icc b u, p.factor x = δ) ∧ (∀ x ∉ Ioo a v, p.factor x = 1) := by
  have he : Disjoint (Ioo a v)ᶜ (Icc b u) := by
    refine disjoint_left.mpr fun x hx hy => hx ?_
    exact ⟨hab.trans_le hy.1,hy.2.trans_lt huv⟩
  obtain ⟨g,hg,hg',hh⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_Ioo.isClosed_compl isClosed_Icc he
  let f := fun y => (-Real.log δ) * g y
  have hf : Continuous f := continuous_const.mul g.continuous
  have hn : ∀ x, 0 ≤ f x :=
    fun x => mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hd.le hl.le)) (hh x).1
  have hz : ∀ x ∉ Ioo a v, f x = 0 := fun x hx => by
    unfold f
    rw [hg hx,Pi.zero_apply,mul_zero]
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := a) (b := v))
      (fun x hx => Ioo_subset_Icc_self (by_contra fun h => hx (hz x h)))
  refine ⟨⟨f,hf,hn,hc⟩,fun x hx => ?_,fun x hx => ?_⟩
  · simp [Test.factor,f,hg' hx,Real.exp_log hd]
  · simp [Test.factor,hz x hx]


theorem mass_lower (hab : a ≤ b) (he : ∀ x ∈ Icc a b, p.factor x = δ) :
    (b-a) * (1-δ) ≤ p.mass := by
  have hh : (∫ x in Icc a b, 1-p.factor x) = (b-a)*(1-δ) := by
    calc
      _ = ∫ _x in Icc a b, 1-δ :=
        setIntegral_congr_fun measurableSet_Icc (fun x hx => by rw [he x hx])
      _ = _ := by
        rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul]
  rw [← hh]
  exact setIntegral_le_integral p.integrable_mass (.of_forall fun x =>
    sub_nonneg.mpr (p.factor_mem x).2)

theorem mass_upper (hab : a ≤ b) (he : ∀ x ∉ Ioo a b, p.factor x = 1) :
    p.mass ≤ b-a := by
  have hh : p.mass = ∫ x in Ioo a b, 1-p.factor x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      sub_eq_zero.mpr (he x hx).symm)).symm
  rw [hh]
  refine (setIntegral_mono_on p.integrable_mass.integrableOn
    (integrableOn_const (C := (1:ℝ)) measure_Ioo_lt_top.ne)
    measurableSet_Ioo (fun x _ => sub_le_self _ (p.factor_mem x).1)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioo_of_le hab,smul_eq_mul,mul_one]

end BerryTabor.Gap
