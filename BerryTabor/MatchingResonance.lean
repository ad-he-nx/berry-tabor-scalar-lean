module

public import BerryTabor.MatchingPacking

@[expose] public section


/-!
# Exceptional-site estimate

This is estimate (5) in Section 4. In a single action chart the frequency
images of distinct sites must be separated by a multiple of h. We prove the
mass estimate first in terms of that separation and then deduce it from an
inverse Lipschitz bound and spacing of actions. The proof does not require
an a priori bound on the number of sites or on the shift of the action grid.
-/

noncomputable section

namespace BerryTabor.Matching

open Filter Finset
open scoped Topology

theorem cutoff_ge_one (τ : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    1 ≤ cutoff τ h := by
  have hm : mesh τ h ≤ 1 :=
    Real.rpow_le_one hh.le hh' (by positivity)
  exact (one_le_inv₀ (mesh_pos τ hh)).mpr hm

/-- h R^d is the cell-boundary error h^(1−αd). -/
theorem cutoff_error_tendsto (τ d : ℕ) (hd : d < τ + 3) :
    Tendsto (fun h => h * cutoff τ h ^ d) (𝓝[>] 0) (𝓝 0) := by
  have hp := (mesh_tendsto τ).pow (τ + 3 - d)
  rw [zero_pow (by omega : τ + 3 - d ≠ 0)] at hp
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [pow_sub₀ _ (mesh_pos τ hh).ne' hd.le, mesh_pow τ hh, cutoff, inv_pow]

variable {ι J V : Type*} [Fintype J] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A single resonant slab has width proportional to δ / ‖k‖^(τ+1). -/
theorem resonant_slab (s : Finset ι) (y : ι → V)
    (B : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) (j₀ : J)
    (k : V) (hk : k ≠ 0) (τ : ℕ) {δ c h M : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 < c) (hh : 0 < h) (hh' : h ≤ 1) (hM : 0 ≤ M)
    (hbound : ∀ i ∈ s, ‖y i‖ ≤ M)
    (hsep : ∀ i ∈ s, ∀ l ∈ s, i ≠ l →
      Real.sqrt (Fintype.card J : ℝ) * (c * h) < ‖y i - y l‖)
    (hres : ∀ i ∈ s, resonant τ δ h (y i) k) :
    (s.card : ℝ) * h ^ Fintype.card J ≤
      slabFactor (Fintype.card J) M c * (3 * δ * ‖k‖⁻¹ ^ (τ + 1) + h) := by
  apply packing_slab_scaled s y B j₀ k hk hc hh hh' hM (by positivity) hbound _ hsep
  intro i hi
  have hp := norm_pos_iff.mpr hk
  calc
    |inner ℝ k (y i)| ≤ 3 * δ / ‖k‖ ^ τ :=
      (le_div_iff₀ (pow_pos hp _)).mpr (hres i hi).2.2
    _ = 3 * δ * ‖k‖⁻¹ ^ (τ + 1) * ‖k‖ := by
      rw [pow_succ, ← mul_assoc, mul_assoc (3 * δ * _), inv_mul_cancel₀ hp.ne',
        mul_one, inv_pow, div_eq_mul_inv]

variable [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L]

/-- A finite family of sites each violating at least one of the divisor tests
has total mass bounded by a constant times δ + h R^d. The constant depends on
the fixed chart and lattice but is independent of h, δ and the sites. -/
theorem resonant_mass (s : Finset ι) (y : ι → V)
    (B : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) (j₀ : J)
    (τ : ℕ) (hτ : Module.finrank ℤ L < τ + 1)
    {δ c a h M : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) (ha : 0 < a)
    (hh : 0 < h) (hh' : h ≤ 1) (hM : 0 ≤ M)
    (hlattice : ∀ k l : L, k ≠ l →
      Real.sqrt (Fintype.card J : ℝ) * a < ‖(k : V) - (l : V)‖)
    (hbound : ∀ i ∈ s, ‖y i‖ ≤ M)
    (hsep : ∀ i ∈ s, ∀ l ∈ s, i ≠ l →
      Real.sqrt (Fintype.card J : ℝ) * (c * h) < ‖y i - y l‖)
    (hres : ∀ i ∈ s, ∃ k : L, resonant τ δ h (y i) (k : V)) :
    (s.card : ℝ) * h ^ Fintype.card J ≤ slabFactor (Fintype.card J) M c *
      (3 * δ * latticeWeight L τ +
        modeFactor (Fintype.card J) a * (h * cutoff τ h ^ Fintype.card J)) := by
  classical
  let d := Fintype.card J
  -- One witness per site suffices; no need to enumerate the whole ball.
  choose mode hm using fun i : ↥s => hres i i.property
  let t : Finset L := univ.image mode
  have ht (k : L) (hk : k ∈ t) : (k : V) ≠ 0 ∧ ‖k‖ ≤ cutoff τ h := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hk
    exact ⟨(hm i).1, (hm i).2.1⟩
  let sites (k : L) := s.filter (fun i => resonant τ δ h (y i) (k : V))
  have hcover : s ⊆ t.biUnion sites := by
    intro i hi
    let j : ↥s := ⟨i, hi⟩
    exact mem_biUnion.mpr ⟨mode j, mem_image_of_mem mode (mem_univ j),
      mem_filter.mpr ⟨hi, hm j⟩⟩
  have hcount := packing_modes L t B ha (cutoff_ge_one τ hh hh')
    (fun k hk => (ht k hk).2) hlattice
  have hsum : ∑ k ∈ t, ‖k‖⁻¹ ^ (τ + 1) ≤ latticeWeight L τ :=
    (ZLattice.summable_norm_pow_inv L _ hτ).sum_le_tsum t (by intros; positivity)
  have hc' : (s.card : ℝ) ≤ ∑ k ∈ t, ((sites k).card : ℝ) := by
    exact_mod_cast (card_le_card hcover).trans card_biUnion_le
  have hf := slabFactor_nonneg d hM hc
  calc
    (s.card : ℝ) * h ^ d ≤ (∑ k ∈ t, ((sites k).card : ℝ)) * h ^ d :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = ∑ k ∈ t, ((sites k).card : ℝ) * h ^ d := sum_mul _ _ _
    _ ≤ ∑ k ∈ t, slabFactor d M c * (3 * δ * ‖k‖⁻¹ ^ (τ + 1) + h) := by
      refine sum_le_sum fun k hk => ?_
      exact resonant_slab (sites k) y B j₀ k (ht k hk).1 τ hδ hc hh hh' hM
        (fun i hi => hbound i (mem_filter.mp hi).1)
        (fun i hi l hl => hsep i (mem_filter.mp hi).1 l (mem_filter.mp hl).1)
        (fun _ hi => (mem_filter.mp hi).2)
    _ = slabFactor d M c * (3 * δ * (∑ k ∈ t, ‖k‖⁻¹ ^ (τ + 1)) + (t.card : ℝ) * h) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hf
      apply add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
      exact (mul_le_mul_of_nonneg_right hcount hh.le).trans_eq (by ring)

open scoped Classical in
/-- The excluded indices in an arbitrary finite sample. -/
def rejected (s : Finset ι) (τ : ℕ) (δ h : ℝ) (y : ι → V) : Finset ι :=
  s.filter (fun i => ∃ k : L, resonant τ δ h (y i) (k : V))

omit [FiniteDimensional ℝ V] [DiscreteTopology L] in
open scoped Classical in
theorem mem_rejected {s : Finset ι} {τ : ℕ} {δ h : ℝ} {y : ι → V} {i : ι} :
    i ∈ rejected L s τ δ h y ↔
      i ∈ s ∧ ∃ k : L, resonant τ δ h (y i) (k : V) :=
  mem_filter

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] in
theorem frequency_separation (d : ℕ) {h D b : ℝ} (hh : 0 < h) (hD : 0 < D)
    (hb : 0 < b) (x x' y y' : V) (hs : b * h < ‖x - x'‖)
    (hinv : ‖x - x'‖ ≤ D * ‖y - y'‖) :
    Real.sqrt (d : ℝ) * (b / ((Real.sqrt (d : ℝ) + 1) * D) * h) < ‖y - y'‖ := by
  let r := Real.sqrt (d : ℝ)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  apply lt_of_le_of_lt (b := b * h / D)
  · change r * (b / ((r + 1) * D) * h) ≤ b * h / D
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hD]
    nlinarith [mul_pos (mul_pos hb hh) hD]
  · rw [div_lt_iff₀ hD, mul_comm _ D]
    exact hs.trans_le hinv

/-- Translated action lattice sites. Shifts may be chosen afresh at each h. -/
def site (h : ℝ) (θ : V) (m : L) : V := h • ((m : V) + θ)

omit [FiniteDimensional ℝ V] [DiscreteTopology L] in
theorem site_difference (h : ℝ) (θ : V) (k l : L) (hh : 0 < h) :
    ‖site L h θ k - site L h θ l‖ = h * ‖(k : V) - (l : V)‖ := by
  rw [site, site, ← smul_sub, add_sub_add_right_eq_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos hh]

variable [IsZLattice ℝ L]

/-- Equation (5) on one chart with τ = d+2. The same constant works for
all finite label types and all translations of the lattice. Geometric data
consist of a bound on the frequencies and a Lipschitz bound for the inverse
frequency chart at sampled points. -/
theorem chart_mass (d : ℕ) (hd : Module.finrank ℝ V = d) (hd' : 0 < d)
    {D M : ℝ} (hD : 0 < D) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} (s : Finset I) (m : I → L) (θ : V)
      (y : I → V) {h δ : ℝ}, 0 < h → h ≤ 1 → 0 ≤ δ →
      Set.InjOn m (s : Set I) →
      (∀ i ∈ s, ‖y i‖ ≤ M) →
      (∀ i ∈ s, ∀ j ∈ s, ‖site L h θ (m i) - site L h θ (m j)‖ ≤ D * ‖y i - y j‖) →
      ((rejected L s (d + 2) δ h y).card : ℝ) * h ^ d ≤
        C * (δ + h * cutoff (d + 2) h ^ d) := by
  have B : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr
  obtain ⟨a, ha, hla⟩ := lattice_separation L d
  obtain ⟨b, hb, hlb⟩ := lattice_separation L 1
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at hlb
  let c := b / ((Real.sqrt (d : ℝ) + 1) * D)
  have hc : 0 < c := by unfold c; positivity
  let f := slabFactor d M c
  let w := latticeWeight L (d + 2)
  let g := modeFactor d a
  have hf : 0 ≤ f := slabFactor_nonneg _ hM hc
  have hw : 0 ≤ w := latticeWeight_nonneg _ _
  have hg : 0 ≤ g := by unfold g modeFactor; positivity
  refine ⟨f * (3 * w + g) + 1, by positivity, ?_⟩
  intro I s m θ y h δ hh hh' hδ hinj hy hinv
  let t := rejected L s (d + 2) δ h y
  have ht (i : I) (hi : i ∈ t) := (mem_rejected L).mp hi
  have hs : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Real.sqrt (d : ℝ) * (c * h) < ‖y i - y j‖ := by
    intro i hi j hj hne
    refine frequency_separation d hh hD hb _ _ _ _ ?_ (hinv i (ht i hi).1 j (ht j hj).1)
    rw [site_difference _ _ _ _ _ hh, mul_comm b h]
    exact mul_lt_mul_of_pos_left
      (hlb _ _ (fun h => hne (hinj (ht i hi).1 (ht j hj).1 h))) hh
  have hτ : Module.finrank ℤ L < d + 2 + 1 := by rw [ZLattice.rank ℝ L, hd]; omega
  have hc' := resonant_mass L t y B ⟨0, hd'⟩ (d + 2) hτ hδ hc ha hh hh' hM
    (by simpa only [Fintype.card_fin] using hla)
    (fun i hi => hy i (ht i hi).1)
    (by simpa only [Fintype.card_fin] using hs) (fun i hi => (ht i hi).2)
  simp only [Fintype.card_fin] at hc'
  let r := h * cutoff (d + 2) h ^ d
  have hr : 0 ≤ r := mul_nonneg hh.le (pow_nonneg
    (zero_le_one.trans (cutoff_ge_one _ hh hh')) _)
  calc
    (t.card : ℝ) * h ^ d ≤ f * (3 * δ * w + g * r) := hc'
    _ ≤ f * ((3 * w + g) * (δ + r)) := by
      apply mul_le_mul_of_nonneg_left _ hf
      nlinarith [mul_nonneg hw hr, mul_nonneg hg hδ]
    _ ≤ (f * (3 * w + g) + 1) * (δ + r) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hδ hr)

end BerryTabor.Matching
