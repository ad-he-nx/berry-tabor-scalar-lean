module

public import BerryTabor.RareRapidGlobal
public import BerryTabor.RapidFormal

@[expose] public section


/-!
# Real Weyl symbols with a prescribed principal term

A local rule for each lower coefficient is replaced by its Hermitian
part. This is the identity on real Weyl symbols. Only orders strictly
below the chosen expansion order are kept.
-/

open Filter Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BerryTabor.Toroidal.RapidModes
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {a : Background J E → Modes J E L}

theorem ModeRule.adjoint (ha : ModeRule a) :
    ModeRule (fun H => Toroidal.adj (a H)) := by
  have hh : LocalModes (fun H => Toroidal.adj (a H)) :=
    fun k => (ha.localModes (-k)).comp Complex.conjCLE.contDiff
  refine ⟨hh,?_⟩
  intro Z Y _ _ _ H hH
  refine ⟨fun j k => (hh k).family hH j,?_⟩
  intro j n N p
  obtain ⟨B,hB,hB',hb⟩ := (ha.joint hH).bound j n N p
  refine ⟨B ∘ Neg.neg,hB.comp_injective neg_injective,fun k => hB' _,?_⟩
  filter_upwards [hb] with q hq
  intro k
  change ‖iteratedFDeriv ℝ n
    (Complex.conjLIE ∘ component (fun z y => a (H z y)) j (-k) q.1) q.2‖ * _ ≤ _
  rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
  simpa only [norm_neg,Function.comp_apply] using hq (-k)

def hermitian (b : Modes J E L) : Modes J E L := (1/2 : ℝ) • (b + Toroidal.adj b)

theorem ModeRule.hermitian (ha : ModeRule a) :
    ModeRule (fun H => hermitian (a H)) := (ha.add ha.adjoint).smul _

omit [NormedSpace ℝ E] in
theorem adj_hermitian (b : Modes J E L) :
    Toroidal.adj (hermitian b) = hermitian b := by
  funext j x k
  simp [Toroidal.adj,hermitian,Complex.real_smul,add_comm,map_ofNat]

omit [NormedSpace ℝ E] in
theorem hermitian_eq {b : Modes J E L} (h : Toroidal.adj b = b) : hermitian b = b := by
  rw [hermitian,h,← two_smul ℝ b,smul_smul]
  norm_num

namespace Formal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {M : Submodule ℤ V} (p : Formal J M)

def physical (K : ℕ) : Formal J M where
  val H i := if i = 0 then Symbol.principal H M else
    if i < K then hermitian (p.val H i) else 0
  rule := by
    intro i
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]; exact ModeRule.principal _
    simp only [ite_eq_right hi]
    by_cases hi' : i < K
    · simp only [ite_eq_left hi']; exact (p.rule i).hermitian
    · simp only [ite_eq_right hi']; exact ModeRule.zero

theorem physical_first (K : ℕ) (H : Background J V) :
    (p.physical K).val H 0 = Symbol.principal H M := by simp [physical]

theorem physical_trunc {K i : ℕ} (H : Background J V) (hK : 0 < K) (hi : K ≤ i) :
    (p.physical K).val H i = 0 := by
  simp [physical,show i ≠ 0 by omega,not_lt.mpr hi]

theorem physical_adj (K : ℕ) (H : Background J V) (i : ℕ) :
    Toroidal.adj ((p.physical K).val H i) = (p.physical K).val H i := by
  simp only [physical]
  split_ifs
  · funext j x k
    by_cases hk : k = 0
    · simp [Toroidal.adj,Symbol.principal,hk]
    have hn : (k : V) ≠ 0 := fun h => hk (Subtype.ext h)
    simp [Toroidal.adj,Symbol.principal,neg_eq_zero,hn]
  · exact adj_hermitian _
  · funext j x k
    simp [Toroidal.adj]

end Formal
end BerryTabor.Toroidal.RapidModes
