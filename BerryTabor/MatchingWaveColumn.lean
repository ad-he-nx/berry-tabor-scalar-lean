module

public import BerryTabor.MatchingWaveUnique

@[expose] public section


/-!
# Weyl column formula with a uniform remainder

Gather the finite sum of operators by displacement, split off the zero
mode, and use the operator remainder on the unit input vector.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Filter Topology Symbol
open scoped Classical

variable {E J : Type} [NormedAddCommGroup E] [Fintype J] {L : Submodule ℤ E}
    {K : ℕ} {p : ℕ → Modes J E L} {Q : Family (Op J L)}

section

variable [NormedSpace ℝ E] (θ : ℝ → J → E)

omit [Fintype J] in
theorem expand_support (K : ℕ) (hp : ∀ i, Nice (p i)) :
    ∃ S : Finset L, 0 ∈ S ∧ ∀ i ∈ Finset.range K, Supported (p i) S := by
  choose s hs using fun i => (hp i).finite
  refine ⟨insert 0 ((Finset.range K).biUnion s),Finset.mem_insert_self _ _,?_⟩
  intro i hi k hk
  exact hs i k fun hk' => hk
    (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,hi,hk'⟩))

theorem expand_vector (h : ℝ) (hp : ∀ i, Nice (p i)) {S : Finset L}
    (hs : ∀ i ∈ Finset.range K, Supported (p i) S) (j : J) (n : L) :
    expand θ K p h (e j n) = ∑ k ∈ S,
      (∑ i ∈ Finset.range K, (h:ℂ)^i * p i j (mid θ h k j n) k) • e j (n+k) := by
  rw [expand,sum_apply]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_apply,quant_supported θ h (hs i hi),sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wave_apply θ h k ((hp i).good k).bounded,
    RCLike.real_smul_eq_coe_smul (K := ℂ),mul_smul]
  simp [mode]

end

variable [InnerProductSpace ℝ E] {θ : ℝ → J → E}
    (hp : Represents θ K Q p) (C : Calculus (Op J L) (Modes J E L) K)
    (hc : ∀ i, C.c i Q = p i) (hreal : ∀ i j x, (p i j x 0).im = 0)

include hc hreal in
omit [Fintype J] [InnerProductSpace ℝ E] in
theorem diagonal_eq (h : ℝ) (j : J) (x : E) :
    (energy C Q h j x : ℂ) = ∑ i ∈ Finset.range K, (h:ℂ)^i * p i j x 0 := by
  rw [energy,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ((p i j x 0).re : ℂ) = p i j x 0 := by
    apply Complex.ext <;> simp [hreal]
  rw [hc,Complex.ofReal_mul,Complex.ofReal_pow,he]

include hp hc hreal in
theorem Represents.column_eq (h : ℝ) (j : J) (n : L) :
    let x := h • ((n:E) + θ h j)
    expand θ K p h (e j n) = (energy C Q h j x : ℂ) • e j n +
      ∑' k : L, column C Q h j x k • e j (n+k) := by
  let x := h • ((n:E) + θ h j)
  obtain ⟨S,hS,hs⟩ := expand_support K hp.nice
  dsimp only
  rw [expand_vector θ h hp.nice hs,← Finset.add_sum_erase _ _ hS,
    diagonal_eq C hc hreal,tsum_eq_sum (s := S.erase 0)]
  · congr 1
    · simp [mid]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hn : (k : E) ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h)
    simp only [column,ite_eq_right hn,hc,mid]
  intro k hk
  by_cases hn : (k:E) = 0
  · simp [column,hn]
  have hu : k ∉ S := fun hi => hk
    (Finset.mem_erase.mpr ⟨fun h => hn (h ▸ rfl),hi⟩)
  rw [column,ite_eq_right hn,Finset.sum_eq_zero,zero_smul]
  intro i hi
  rw [hc,show p i j (x + (h/2) • (k:E)) k = 0 from
    congrFun (congrFun (hs i hi k hu) j) _,mul_zero]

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

end BerryTabor.Toroidal
