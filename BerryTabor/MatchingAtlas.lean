module

public import BerryTabor.MatchingResonance

@[expose] public section


/-!
# Finite unions of action rectangles

An atlas records labels, shifts and frequency maps on a fixed list of charts.
Within each chart the action labels are distinct and the inverse frequency
map satisfies a uniform Lipschitz bound at the sampled sites.
-/

noncomputable section

namespace BerryTabor.Matching

open Filter Finset
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Geometric data with one action lattice per rectangle. The full label set
is allowed to depend on h. -/
structure Atlas (L : Submodule ℤ V) (I J : Type*) (h D M C : ℝ) where
  chart : I → J
  lattice : I → L
  unique : Function.Injective (fun i => (chart i, lattice i))
  shift : J → V
  ω : J → V → V
  lip : ∀ j x y, ‖ω j x - ω j y‖ ≤ C * ‖x - y‖
  bound : ∀ i, ‖ω (chart i) (site L h (shift (chart i)) (lattice i))‖ ≤ M
  inverse : ∀ i i' j, chart i = j → chart i' = j →
    ‖site L h (shift j) (lattice i) - site L h (shift j) (lattice i')‖ ≤ D *
      ‖ω j (site L h (shift j) (lattice i)) - ω j (site L h (shift j) (lattice i'))‖

namespace Atlas

variable {L : Submodule ℤ V} {I J : Type*} {h D M C : ℝ}
variable (p : Atlas L I J h D M C)

def action (i : I) := site L h (p.shift (p.chart i)) (p.lattice i)
def freq (i : I) := p.ω (p.chart i) (p.action i)

open scoped Classical in
/-- Indices left over after excising the low-mode resonances. -/
def keep [Fintype I] (d : ℕ) (δ : ℝ) : Finset I :=
  (rejected L univ (d + 2) δ h p.freq)ᶜ

theorem good [Fintype I] (d : ℕ) (δ : ℝ) (i : ↥(p.keep d δ)) (k : L) :
    ¬ resonant (d + 2) δ h (p.freq i.val) (k : V) := by
  classical
  intro hres
  exact mem_compl.mp i.property ((mem_rejected L).mpr ⟨mem_univ _, k, hres⟩)

end Atlas

variable [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Equation (5) with a fixed number of charts, uniformly in how many sites
are sampled in each chart. -/
theorem atlas_mass (d : ℕ) (hd : Module.finrank ℝ V = d) (hd' : 0 < d)
    (J : Type*) [Fintype J] {D M : ℝ} (hD : 0 < D) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ {I : Type*} [Fintype I] {h C δ : ℝ}, 0 < h → h ≤ 1 → 0 ≤ δ →
      ∀ p : Atlas L I J h D M C,
      h ^ d * ((Fintype.card I : ℝ) - ((p.keep d δ).card : ℝ)) ≤
        B * (δ + h * cutoff (d + 2) h ^ d) := by
  classical
  obtain ⟨A, hA, hchart⟩ := chart_mass L d hd hd' hD hM
  refine ⟨(Fintype.card J : ℝ) * A + 1, by positivity, ?_⟩
  intro I _ h C δ hh hh' hδ p
  let s (j : J) := univ.filter (fun i => p.chart i = j)
  let t (j : J) := rejected L (s j) (d + 2) δ h p.freq
  let bad := rejected L univ (d + 2) δ h p.freq
  have hcover : bad ⊆ univ.biUnion t := by
    intro i hi
    have hr := ((mem_rejected L).mp hi).2
    exact mem_biUnion.mpr ⟨p.chart i, mem_univ _, (mem_rejected L).mpr
      ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, hr⟩⟩
  have hb : (bad.card : ℝ) ≤ ∑ j, ((t j).card : ℝ) := by
    exact_mod_cast (card_le_card hcover).trans card_biUnion_le
  let r := δ + h * cutoff (d + 2) h ^ d
  have hr : 0 ≤ r := add_nonneg hδ (mul_nonneg hh.le (pow_nonneg
    (zero_le_one.trans (cutoff_ge_one _ hh hh')) _))
  have hm (j : J) : ((t j).card : ℝ) * h ^ d ≤ A * r := by
    have hj (i : I) (hi : i ∈ s j) : p.chart i = j := (mem_filter.mp hi).2
    apply hchart (s j) p.lattice (p.shift j) p.freq hh hh' hδ
    · intro i hi l hl heq
      exact p.unique (Prod.ext ((hj i hi).trans (hj l hl).symm) heq)
    · exact fun i _ => p.bound i
    · intro i hi l hl
      simpa only [Atlas.freq, Atlas.action, hj i hi, hj l hl] using
        p.inverse i l j (hj i hi) (hj l hl)
  have heq : (Fintype.card I : ℝ) - ((p.keep d δ).card : ℝ) = bad.card := by
    change (Fintype.card I : ℝ) - ((badᶜ.card : ℕ) : ℝ) = _
    rw [card_compl, Nat.cast_sub (card_le_univ _)]
    ring
  calc
    _ = (bad.card : ℝ) * h ^ d := by rw [heq, mul_comm]
    _ ≤ (∑ j, ((t j).card : ℝ)) * h ^ d := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ∑ j, ((t j).card : ℝ) * h ^ d := sum_mul _ _ _
    _ ≤ ∑ _j : J, A * r := sum_le_sum (fun j _ => hm j)
    _ = (Fintype.card J : ℝ) * A * r := by rw [sum_const, nsmul_eq_mul, card_univ, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hr

/-- At each tolerance choose the divisor threshold before the semiclassical
limit. Once fixed, the same threshold works throughout the tail of h. -/
theorem eventually_atlas_mass (d : ℕ) (hd : Module.finrank ℝ V = d) (hd' : 0 < d)
    (J : Type*) [Fintype J] {D M ε : ℝ} (hD : 0 < D) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {I : Type*} [Fintype I] {C : ℝ} (p : Atlas L I J h D M C),
        h ^ d * ((Fintype.card I : ℝ) - ((p.keep d δ).card : ℝ)) ≤ ε := by
  obtain ⟨B, hB, hbound⟩ := atlas_mass L d hd hd' J hD hM
  refine ⟨ε / B, by positivity, ?_⟩
  intro δ hδ hsmall
  have hlim : Tendsto (fun h => B * (δ + h * cutoff (d + 2) h ^ d)) (𝓝[>] 0) (𝓝 (B * δ)) := by
    simpa using ((cutoff_error_tendsto (d + 2) d (by omega)).const_add δ).const_mul B
  have he : B * δ < ε := by rw [mul_comm]; exact (lt_div_iff₀ hB).mp hsmall
  filter_upwards [hlim.eventually (gt_mem_nhds he), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with h hb hh h1
  intro I inst C p
  exact (hbound hh (le_of_lt h1) hδ.le p).trans (le_of_lt hb)

end BerryTabor.Matching
