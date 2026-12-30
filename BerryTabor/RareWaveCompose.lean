module

public import BerryTabor.RareWaveOperator
public import BerryTabor.WeylLinear

@[expose] public section


/-!
# Composition of finite-mode Weyl quantizations

The Taylor bounds for pairs of frequencies are summed in operator norm.
Different pairs can contribute to the same output mode. No orthogonality
of those contributions is required.
-/

open Filter Set Topology

noncomputable section

namespace BerryTabor.Toroidal
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {L : Submodule ℤ E} (θ : ℝ → J → E)
    {a b : Modes J E L} {s t : Finset L}

theorem quant_productTerm (h : ℝ) (s t : Finset L) (ha : Nice a) (hb : Nice b) (i : ℕ) :
    quant θ h (productTerm s t a b i) =
      ∑ k ∈ s, ∑ l ∈ t, wave θ h (k+l) (term (mode a k) (mode b l) (k:E) (l:E) i) := by
  let F (k l : L) := term (mode a k) (mode b l) (k:E) (l:E) i
  have hf (k l : L) : Good (F k l) := (ha.good k).term_good (hb.good l) _ _ _
  have hn (k l : L) := Nice.single (k+l) (hf k l)
  have he (k : L) := quant_finset θ h t (fun l _ => hn k l)
  unfold productTerm
  erw [quant_finset θ h s (fun k _ => Nice.sum t (fun l _ => hn k l))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he k]
  exact Finset.sum_congr rfl fun l _ => quant_spike θ h (k+l) (hf k l)

theorem expand_productTerm (K : ℕ) (h : ℝ) (s t : Finset L) (ha : Nice a) (hb : Nice b) :
    expand θ K (productTerm s t a b) h =
      ∑ k ∈ s, ∑ l ∈ t, ∑ i ∈ Finset.range K, h^i •
        wave θ h (k+l) (term (mode a k) (mode b l) (k:E) (l:E) i) := by
  simp only [expand, quant_productTerm θ h s t ha hb,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem compose (K : ℕ) (ha : Nice a) (hb : Nice b) (hs : Supported a s) (ht : Supported b t) :
    Remainder K ((fun h => quant θ h a * quant θ h b) - expand θ K (productTerm s t a b)) := by
  choose C hC hc using fun k l : L => wave_compose θ k l K (ha.good k) (hb.good l)
  refine ⟨∑ k ∈ s, ∑ l ∈ t, C k l,
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hC k l,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [Pi.sub_apply,quant_sum θ h ha hs,quant_sum θ h hb ht,
    expand_productTerm θ K h s t ha hb,Finset.sum_mul,
    ← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun l _ => hc k l h hh

end BerryTabor.Toroidal
