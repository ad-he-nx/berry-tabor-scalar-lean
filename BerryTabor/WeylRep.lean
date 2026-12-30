module

public import BerryTabor.WeylLinear
public import BerryTabor.Remainder

@[expose] public section


/-! # The real vector space of finite-order expansions -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Filter Topology
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {L : Submodule ℤ E} {θ : ℝ → J → E}
    {a b : Modes J E L} {K : ℕ} {p r : ℕ → Modes J E L}
    {Q W : Family (Op J L)}


lemma quant_smul (θ : ℝ → J → E) (h t : ℝ) (ha : Nice a) :
    quant θ h (t • a) = t • quant θ h a := by
  obtain ⟨s,hs⟩ := ha.finite
  have hh : Supported (t • a) s := by
    intro k hk
    rw [mode_smul,hs k hk,smul_zero]
  rw [quant_supported θ h hh,quant_supported θ h hs,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t (wave _ _ _ _),← wave_smul _ _ _ _ (ha.good k).bounded]
  congr 1


omit [Fintype J] in
@[simp] lemma expand_zero (θ : ℝ → J → E) (K : ℕ) :
    expand θ K (0 : ℕ → Modes J E L) = 0 := by
  funext h
  simp only [expand,Pi.zero_apply,quant_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  apply ContinuousLinearMap.ext
  intro v
  change (h^i) • (0 : F J L) = 0
  exact smul_zero (h^i)

namespace Represents

omit [Fintype J] in
theorem of_error (θ : ℝ → J → E) (h : Remainder K Q) :
    Represents θ K Q 0 := by
  refine ⟨fun _ => Nice.zero, fun _ _ => rfl,?_⟩
  simpa using h

theorem add (hp : Represents θ K Q p) (hr : Represents θ K W r) :
    Represents θ K (Q+W) (p+r) := by
  refine ⟨fun i => (hp.nice i).add (hr.nice i),fun i hi => ?_,?_⟩
  · rw [Pi.add_apply,hp.trunc i hi,hr.trunc i hi,add_zero]
  have he : expand θ K (p+r) = expand θ K p + expand θ K r := by
    funext h
    simp only [expand,Pi.add_apply,fun i => quant_add θ h (hp.nice i) (hr.nice i),
      smul_add,Finset.sum_add_distrib]
  rw [he,add_sub_add_comm]
  exact hp.error.add hr.error

theorem smul (hp : Represents θ K Q p) (t : ℝ) :
    Represents θ K (t • Q) (t • p) := by
  refine ⟨fun i => (hp.nice i).smul t,fun i hi => ?_,?_⟩
  · rw [Pi.smul_apply,hp.trunc i hi,smul_zero]
  have he : expand θ K (t • p) = t • expand θ K p := by
    funext h
    simp only [expand,Pi.smul_apply,fun i => quant_smul θ h t (hp.nice i),Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [he]
  have heq : t • (Q - expand θ K p) = t • Q - t • expand θ K p := by
    funext h
    simp only [Pi.smul_apply,Pi.sub_apply]
    exact smul_sub _ _ _
  exact heq ▸ hp.error.smul t

end Represents
end BerryTabor.Toroidal
