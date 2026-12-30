module

public import BerryTabor.RapidJointDivisor
public import BerryTabor.RareWaveGerm
public import BerryTabor.ConcentrationRapidDecay

@[expose] public section


/-! # Local rules with rapid angular decay, preserved by all formal operations -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Filter Set Topology Symbol
open scoped ContDiff Classical

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {a b : Background J E → Modes J E L}

structure ModeRule (a : Background J E → Modes J E L) : Prop where
  localModes : LocalModes a
  joint : ∀ {Z Y : Type} [TopologicalSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Z → Y → Background J E}, (∀ j, Cube.Family (fun z (r : Y × E) => H z r.1 j r.2)) →
      Joint (fun z y => a (H z y))

namespace ModeRule

theorem zero : ModeRule (0 : Background J E → Modes J E L) := by
  refine ⟨LocalModes.zero,?_⟩
  intro Z Y _ _ _ H hh
  refine ⟨fun _ _ => Cube.Family.constant contDiff_const,?_⟩
  intro j n N p
  refine ⟨0,summable_zero,fun _ => le_rfl,Eventually.of_forall fun q k => ?_⟩
  change ‖iteratedFDeriv ℝ n (0 : Y × E → ℂ) q.2‖ * _ ≤ (0:ℝ)
  rw [iteratedFDeriv_zero,Pi.zero_apply,norm_zero,zero_mul]

theorem constant [FiniteDimensional ℝ E] [DiscreteTopology L] {u : Modes J E L}
    (hu : RapidModes u) : ModeRule (fun _ : Background J E => u) := by
  refine ⟨fun k => Local.constant (hu.good k).smooth,?_⟩
  intro Z Y _ _ _ H hh
  refine ⟨fun j k => Cube.Family.constant (((hu.good k).smooth j).comp contDiff_snd),?_⟩
  intro j n N p
  obtain ⟨B,hB,hB',hb⟩ := hu.dominated n N
  refine ⟨B,hB,hB',Eventually.of_forall fun q k => ?_⟩
  let T := ContinuousLinearMap.snd ℝ Y E
  have ht : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]; exact norm_snd_le x
  change ‖iteratedFDeriv ℝ n (mode u k j ∘ T) q.2‖ * _ ≤ _
  rw [T.iteratedFDeriv_comp_right ((hu.good k).smooth j) _ (by simp)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hb k j (T q.2))
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (by simp only [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) ht)

theorem add (ha : ModeRule a) (hb : ModeRule b) : ModeRule (a+b) :=
  ⟨ha.localModes.add hb.localModes,fun hh => (ha.joint hh).add (hb.joint hh)⟩

theorem smul (ha : ModeRule a) (c : ℝ) : ModeRule (c • a) :=
  ⟨ha.localModes.smul c,fun hh => (ha.joint hh).smul c⟩

theorem neg (ha : ModeRule a) : ModeRule (-a) := by simpa using ha.smul (-1)

theorem sub (ha : ModeRule a) (hb : ModeRule b) : ModeRule (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sum {ι : Type*} (s : Finset ι) {v : ι → Background J E → Modes J E L}
    (hv : ∀ i ∈ s, ModeRule (v i)) : ModeRule (fun H => ∑ i ∈ s, v i H) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self _ _)).add (ih fun _ hj => hv _ (Finset.mem_insert_of_mem hj))

theorem product (ha : ModeRule a) (hb : ModeRule b) (i : ℕ) :
    ModeRule (fun H => productTerm (a H) (b H) i) := by
  have ht (k l : L) := (ha.localModes k).term (hb.localModes l) k l i
  have hj {Z Y : Type} [TopologicalSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {H : Z → Y → Background J E}
      (hh : ∀ j, Cube.Family (fun z (r : Y × E) => H z r.1 j r.2)) :
      Joint (fun z y => productTerm (a (H z y)) (b (H z y)) i) :=
    (ha.joint hh).product (hb.joint hh) i (fun j k l => (ht k l).family hh j)
  refine ⟨fun m => ⟨?_,fun hh j => (hj hh).family j m⟩,fun hh => hj hh⟩
  intro H H' j x he
  exact tsum_congr fun k => (ht k (m-k)).germ he

end ModeRule
end BerryTabor.Toroidal.RapidModes
