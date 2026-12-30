module

public import BerryTabor.ConcentrationWeylGrid

@[expose] public section


/-!
# Weyl law for a bounded perturbation of a lattice multiplier

The spectral basis of the perturbed operator counts labels with
multiplicity. At every scale the two bases can be unrelated, and the
shift can be arbitrary. The limiting mass is the volume of the
principal band.
-/

noncomputable section

namespace BerryTabor.Weyl

open Batch Filter MeasureTheory Set Topology
open Rare.Box (Point Label site)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : ℕ} {a b δ : ℝ} {H : Point d → ℝ} {S : ℝ → SpectralBand} {T : ℝ → E →L[ℂ] E}

theorem perturbed_radius (hc : Continuous H) {μ r : ℝ} (hr : 0 < r)
    (hne : ∀ᵐ x ∂volume, |H x - μ| ≠ r) (hδ : 0 < δ)
    (hB : Bornology.IsBounded (tube H μ (r+δ)))
    (u : ℝ → Point d) (hT : Tendsto T (𝓝[>] 0) (𝓝 0))
    (hJ : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k, k ∈ (S h).labels ↔ |(S h).energy k - μ| ≤ r)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ (v : HilbertBasis (Label d) ℂ E) (w : HilbertBasis (S h).K ℂ E),
        Perturbs v (fun i => H (site (u h) h i)) w (S h).energy (T h)) :
    Weyl d (fun h => (S h).read) (volume.real (tube H μ r)) := by
  let q (h : ℝ) := ‖T h‖ + h
  have ht : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [q,id_eq,norm_zero,zero_add] using hT.norm.add hh
  have hn : Tendsto (fun h => r - q h) (𝓝[>] 0) (𝓝 r) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := r)).sub ht
  have hp : Tendsto (fun h => r + q h) (𝓝[>] 0) (𝓝 r) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := r)).add ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tube_limit hc hn hne hδ hB u) (tube_limit hc hp hne hδ hB u) ?_ ?_
  · filter_upwards [hs,hJ,ht.eventually (gt_mem_nhds hr),self_mem_nhdsWithin]
      with h hspec hj hsmall (hh : 0 < h)
    obtain ⟨v,w,he⟩ := hspec
    have hsub : tube H μ (r - q h) ⊆ tube H μ (r+δ) := by
      intro x hx
      have hl : r - q h ≤ r + δ := by unfold q; linarith [norm_nonneg (T h)]
      exact le_trans hx hl
    have hi := he.count (ambient (tube H μ (r - q h)) h (u h)) (S h).labels
      (μ := μ) (r := r - q h) (R := r) (sub_nonneg.mpr (le_of_lt hsmall))
      (by unfold q; linarith)
      (fun _ hx => (mem_ambient (hB.subset hsub) hh).mp hx)
      (fun _ hx => (lt_of_not_ge (mt (hj _).mpr hx)).le)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le d)
    change _ ≤ (Fintype.card ↥(S h).labels : ℝ)
    rw [Fintype.card_coe]
    exact_mod_cast hi
  filter_upwards [hs,hJ,ht.eventually (gt_mem_nhds hδ),self_mem_nhdsWithin]
    with h hspec hj hsmall (hh : 0 < h)
  obtain ⟨v,w,he⟩ := hspec
  have hsub : tube H μ (r + q h) ⊆ tube H μ (r+δ) := fun _ hx =>
    le_trans hx (add_le_add le_rfl (le_of_lt hsmall))
  have hi := he.symm.count (S h).labels (ambient (tube H μ (r + q h)) h (u h))
    (μ := μ) (r := r) (R := r + q h) hr.le
    (by rw [norm_neg,LinearIsometryEquiv.norm_map]; unfold q; linarith)
    (fun _ hx => (hj _).mp hx)
    (fun _ hx => (lt_of_not_ge (mt (mem_ambient (hB.subset hsub) hh).mpr hx)).le)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le d)
  change (Fintype.card ↥(S h).labels : ℝ) ≤ _
  rw [Fintype.card_coe]
  exact_mod_cast hi

theorem perturbed (hc : Continuous H) (hab : a < b)
    (ha : volume (H ⁻¹' {a}) = 0) (hb : volume (H ⁻¹' {b}) = 0)
    (hδ : 0 < δ) (hB : Bornology.IsBounded (H ⁻¹' Icc (a-δ) (b+δ)))
    (u : ℝ → Point d) (hT : Tendsto T (𝓝[>] 0) (𝓝 0))
    (hJ : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc a b)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ (v : HilbertBasis (Label d) ℂ E) (w : HilbertBasis (S h).K ℂ E),
        Perturbs v (fun i => H (site (u h) h i)) w (S h).energy (T h)) :
    Weyl d (fun h => (S h).read) (volume.real (H ⁻¹' Icc a b)) := by
  rw [← tube_eq]
  refine perturbed_radius hc (half_pos (sub_pos.mpr hab)) ?_ hδ ?_ u hT ?_ hs
  · have hh : ∀ᵐ x ∂volume, H x ≠ a ∧ H x ≠ b :=
      (show ∀ᵐ x ∂volume, H x ≠ a by simpa [ae_iff,preimage] using ha).and
        (by simpa [ae_iff,preimage] using hb)
    filter_upwards [hh] with x hx
    intro he
    rcases le_total 0 (H x - (a+b)/2) with h | h
    · rw [abs_of_nonneg h] at he
      exact hx.2 (by linarith)
    rw [abs_of_nonpos h] at he
    exact hx.1 (by linarith)
  · exact hB.subset (fun _ hx => mem_tube.mp hx)
  filter_upwards [hJ] with h hh
  intro k
  rw [(S h).mem,hh]
  rw [abs_le,mem_Icc]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

end BerryTabor.Weyl

