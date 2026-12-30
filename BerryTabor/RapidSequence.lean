module

public import BerryTabor.RapidModeRule
public import BerryTabor.RapidTerms

@[expose] public section


/-! # Joint regularity through all orders of the rapid angular series -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Filter Set Topology Symbol
open scoped ContDiff Classical

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {a b : Background J E → Modes J E L}

namespace ModeRule
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {M : Submodule ℤ V} {u : Background J V → Modes J V M}
    {freq : Background J V → J → V → V}

theorem principal (M : Submodule ℤ V) :
    ModeRule (fun H : Background J V => Symbol.principal H M) := by
  refine ⟨LocalModes.principal M,?_⟩
  intro Z Y _ _ _ H hh
  refine ⟨fun j k => (LocalModes.principal M k).family hh j,?_⟩
  intro j n N p
  let f (z : Z) (r : Y × V) := Symbol.principal (H z r.1) M j r.2 0
  have hf : Cube.Family f := (LocalModes.principal M 0).family hh j
  let C := ‖iteratedFDeriv ℝ n (f p.1) p.2‖ + 1
  let B (k : M) := if k = 0 then C else (0 : ℝ)
  have he : Summable B := summable_of_ne_finset_zero (s := {0}) fun k hk =>
    ite_eq_right (mt Finset.mem_singleton.mpr hk)
  refine ⟨B,he,fun k => by unfold B C; split <;> positivity,?_⟩

  have hl : ∀ᶠ q in 𝓝 p, ‖iteratedFDeriv ℝ n (f q.1) q.2‖ < C :=
    (hf.joint n).norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hl] with q hq
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [B,ite_true,norm_zero,add_zero,one_pow,mul_one]
    exact hq.le
  have hn : (k : V) ≠ 0 := fun h => hk (Subtype.ext h)
  have he' : component (fun z y => Symbol.principal (H z y) M) j k q.1 = 0 := by
    funext x
    simp [component,slice,mode,Symbol.principal,hn]
  simp [he',B,hk]

theorem multiplier (hu : ModeRule u) (hf : Local freq) (δ : ℝ) (τ : ℕ) :
    ModeRule (fun H => Symbol.multiplier (freq H) δ τ (u H)) := by
  have h := hu.localModes.multiplier hf δ τ
  refine ⟨h,?_⟩
  intro Z Y _ _ _ H hh
  exact (hu.joint hh).inverse (w := fun z y => freq (H z y))
    (hf.family hh) δ τ (fun j k => (h k).family hh j)

end ModeRule


def SeqRule (p : Background J E → ℕ → Modes J E L) : Prop :=
  ∀ i, ModeRule (fun H => p H i)

namespace SeqRule

variable {p r : Background J E → ℕ → Modes J E L}

theorem zero : SeqRule (0 : Background J E → ℕ → Modes J E L) := fun _ => ModeRule.zero

theorem add (hp : SeqRule p) (hr : SeqRule r) : SeqRule (p+r) :=
  fun i => (hp i).add (hr i)

theorem sub (hp : SeqRule p) (hr : SeqRule r) : SeqRule (p-r) :=
  fun i => (hp i).sub (hr i)

theorem smul (hp : SeqRule p) (c : ℝ) : SeqRule (c • p) :=
  fun i => (hp i).smul c

theorem sum {ι : Type*} (s : Finset ι) {v : ι → Background J E → ℕ → Modes J E L}
    (hv : ∀ i ∈ s, SeqRule (v i)) : SeqRule (fun H => ∑ i ∈ s, v i H) := by
  intro i
  simp only [Finset.sum_apply]
  exact ModeRule.sum s (v := fun j H => v j H i) fun j hj => hv j hj i

theorem mono (ha : ModeRule a) (K m : ℕ) :
    SeqRule (fun H => Toroidal.mono K m (a H)) := by
  intro i
  by_cases hi : i = m ∧ i < K
  · simp only [Toroidal.mono,ite_eq_left hi]; exact ha
  · simp only [Toroidal.mono,ite_eq_right hi]; exact ModeRule.zero

theorem pair (ha : ModeRule a) (hb : ModeRule b) (K m n : ℕ) :
    SeqRule (fun H => RapidModes.pair K m n (a H) (b H)) :=
  sum (Finset.range K) (v := fun i H => Toroidal.mono K (m+n+i)
    (productTerm (a H) (b H) i)) fun i _ => mono (ha.product hb i) _ _

theorem productSeq (hp : SeqRule p) (hr : SeqRule r) (K : ℕ) :
    SeqRule (fun H => RapidModes.productSeq K (p H) (r H)) :=
  sum (Finset.range K) (v := fun i H => ∑ j ∈ Finset.range K,
    RapidModes.pair K i j (p H i) (r H j)) fun i _ =>
      sum (Finset.range K) (v := fun j H =>
        RapidModes.pair K i j (p H i) (r H j)) fun j _ =>
          pair (hp i) (hr j) _ _ _

theorem commSeq (hp : SeqRule p) (hr : SeqRule r) (K : ℕ) :
    SeqRule (fun H => RapidModes.commSeq K (p H) (r H)) :=
  (hp.productSeq hr K).sub (hr.productSeq hp K)

end SeqRule

end BerryTabor.Toroidal.RapidModes
