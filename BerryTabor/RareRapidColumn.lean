module

public import BerryTabor.MatchingWaveModel
public import BerryTabor.ConcentrationRapidStar

@[expose] public section


/-!
# Weyl columns for infinite rapid angular series

The angular sum converges absolutely before and after application to
a unit vector. Removing the diagonal is subtraction of a single term.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Filter Topology Symbol
open scoped Classical

variable {E J : Type} [NormedAddCommGroup E] [Fintype J] {L : Submodule ℤ E}
    {K : ℕ} {p : ℕ → Modes J E L} {Q : Family (Op J L)}

section

variable [NormedSpace ℝ E] (θ : ℝ → J → E) [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem expand_vector (h : ℝ) (hp : ∀ i, RapidModes (p i)) (j : J) (n : L) :
    HasSum (fun k : L =>
      (∑ i ∈ Finset.range K, (h:ℂ)^i * p i j (mid θ h k j n) k) • e j (n+k))
      (expand θ K p h (e j n)) := by
  rw [expand,sum_apply]
  have hv (i : ℕ) : HasSum (fun k : L =>
      ((h:ℂ)^i * p i j (mid θ h k j n) k) • e j (n+k))
      ((h^i • quant θ h (p i)) (e j n)) := by
    rw [smul_apply]
    have hs := ((hp i).quant_summable θ h).hasSum.mapL (ContinuousLinearMap.apply ℂ _ (e j n))
    apply (hs.const_smul (h^i)).congr_fun
    intro k
    rw [ContinuousLinearMap.apply_apply,wave_apply θ h k ((hp i).good k).bounded,
      RCLike.real_smul_eq_coe_smul (K := ℂ),mul_smul]
    simp [mode]
  exact (hasSum_sum (s := Finset.range K) (fun i _ => hv i)).congr_fun
    (fun k => Finset.sum_smul)

end

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]
    {θ : ℝ → J → E} (hp : Represents θ K Q p) (C : Calculus (Op J L) (Modes J E L) K)
    (hc : ∀ i, C.c i Q = p i) (hreal : ∀ i j x, (p i j x 0).im = 0)

include hp hc hreal in
theorem Represents.column_eq (h : ℝ) (j : J) (n : L) :
    let x := h • ((n:E) + θ h j)
    expand θ K p h (e j n) = (energy C Q h j x : ℂ) • e j n +
      ∑' k : L, column C Q h j x k • e j (n+k) := by
  let x := h • ((n:E) + θ h j)
  let d := (energy C Q h j x : ℂ) • e j n
  have hh := (expand_vector (K := K) θ h hp.nice j n).sub (hasSum_ite_eq (0:L) d)
  have he : HasSum (fun k : L => column C Q h j x k • e j (n+k)) (expand θ K p h (e j n) - d) := by
    refine hh.congr_fun fun k => ?_
    by_cases hk : k = 0
    · subst k
      simp only [d,diagonal_eq C hc hreal]
      simp [column,mid,x]
    have hn : (k : E) ≠ 0 := fun h => hk (Subtype.ext h)
    simp only [column,ite_eq_right hn,ite_eq_right hk,sub_zero,hc,mid,x]
  dsimp only
  rw [he.tsum_eq]
  exact (add_sub_cancel _ _).symm

include hp hc hreal in
theorem Represents.column_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (j : J) (n : L),
      let x := h • ((n:E) + θ h j)
      ‖Q h (e j n) - ((energy C Q h j x : ℂ) • e j n +
        ∑' k : L, column C Q h j x k • e j (n+k))‖ ≤ B * h^K := by
  obtain ⟨B,hB,hb⟩ := hp.error
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with h hh
  intro j n
  dsimp only
  rw [← hp.column_eq C hc hreal h j n,← sub_apply]
  apply ((Q h - expand θ K p h).le_opNorm _).trans
  rw [e_norm,mul_one]
  exact hh

end BerryTabor.Toroidal.RapidModes
