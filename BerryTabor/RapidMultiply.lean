module

public import BerryTabor.RapidTerms
public import BerryTabor.RapidCoeff
public import BerryTabor.RareRapidClosed
public import BerryTabor.ConcentrationRapidCompose
public import BerryTabor.WeylMultiply

@[expose] public section


/-! # Operator products of symbols with rapidly decreasing harmonics -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Symbol Filter Topology Set
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {a b : Modes J E L}

variable [FiniteDimensional ℝ E] [DiscreteTopology L] {θ : ℝ → J → E}
    {K : ℕ} {p r : ℕ → Modes J E L} {Q W : Family (Op J L)}

theorem basic_mul (θ : ℝ → J → E) (K m n : ℕ)
    (ha : RapidModes a) (hb : RapidModes b) (hs : Uniform a) (_ht : Uniform b) :
    Represents θ K (basic θ m a * basic θ n b) (pair K m n a b) := by
  have hh : Represents θ K (liftPower (m+n) (expand θ K (productTerm a b)))
      (pair K m n a b) := by
    rw [power_sum,pair]
    exact Represents.sum _ fun i _ => basic_rep θ _ _ (ha.productTerm_rapid hb hs i) (hs.productTerm b i)
  apply hh.perturb
  have he := (lift_order (m+n) (compose θ K ha hb)).weaken
    (show K ≤ m+n+K by omega)
  convert he using 1
  funext h
  simp only [basic,liftPower,Pi.sub_apply,Pi.mul_apply,smul_sub,pow_add]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  let T := (quant θ h a).restrictScalars ℝ
  change h ^ m • T (h ^ n • (quant θ h b) v) = (h^m * h^n) • T ((quant θ h b) v)
  rw [map_smul,smul_smul]

theorem Represents.mul (hp : Represents θ K Q p) (hr : Represents θ K W r)
    :
    Represents θ K (Q * W) (productSeq K p r) := by
  refine Represents.perturb ?_ (hp.mul_error hr)
  rw [expand_sum,expand_sum,Finset.sum_mul,productSeq]
  refine Represents.sum _ fun i _ => ?_
  rw [Finset.mul_sum]
  exact Represents.sum _ fun j _ =>
    basic_mul θ _ i j (hp.nice i) (hr.nice j) (hp.uniform i) (hr.uniform j)

theorem Represents.bracket (hp : Represents θ K Q p) (hr : Represents θ K W r)
    :
    Represents θ K (Symbol.bracket Q W) (commSeq K p r) := by
  have hh := (hp.mul hr).add ((hr.mul hp).smul (-1))
  have he : (-1:ℝ) • (W*Q) = -(W*Q) := by
    funext h
    apply ContinuousLinearMap.ext
    intro v
    change (-1:ℝ) • ((W*Q) h v) = -((W*Q) h v)
    exact neg_one_smul ℝ _
  rw [he,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg] at hh
  exact hh

end BerryTabor.Toroidal.RapidModes
