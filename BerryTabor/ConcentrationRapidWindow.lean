module

public import BerryTabor.ConcentrationRapidLower

@[expose] public section


/-!
# Compact spectra and support of the short operator

The compactified principal multiplier and the short coupling yield an
ordinary compact self-adjoint operator. Its shifted readout equals that
of the corresponding unbounded multiplier plus short coupling.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes.Lower

open MeasureTheory Set Probe Filter Topology Symbol
open scoped ContDiff
open Rare.Box (Point core partial₀)
open IntegralActions (Space coord lattice)

variable {d c r : ℕ} {a b : ℝ} {S : SpectralBand} {h : ℝ}
    (A : Lower d) (θ : Offset d) {f : Point d → ℝ} {H : Batch.FunctionSpace d}

theorem decompose (f : Point d → ℝ) (h : ℝ) :
    A.operator f θ h = quant θ h (Symbol.principal (lift f) (lattice d)) + A.coupling θ h := by
  unfold operator expand
  rw [← Finset.sum_range_add_sum_Ico _ (by unfold order; omega : 1 ≤ order d),
    Finset.sum_range_one,pow_zero]
  have hu : (1:ℝ) • quant θ h (Symbol.principal (lift f) (lattice d)) =
      quant θ h (Symbol.principal (lift f) (lattice d)) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [smul_apply,one_smul]
  rw [show A.coefficients f 0 = principal (lift f) (lattice d) by simp [coefficients],hu,coupling]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_Ico.mp hi
  simp [coefficients,hi.2,show i ≠ 0 by omega]

theorem short_decompose (f : Point d → ℝ) (h : ℝ) :
    A.shortOperator f θ h = quant θ h (Symbol.principal (lift f) (lattice d)) +
      A.shortCoupling θ h := by
  rw [shortOperator,Pi.sub_apply,Pi.sub_apply,A.decompose]
  abel

theorem principal_nice (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Nice (principal (lift f) (lattice d)) :=
  Nice.principal _ (fun _ => hf.comp (coord _).contDiff)
    (fun _ => hc.comp_homeomorph (coord _).toHomeomorph)

theorem shortOperator_sa (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (h : ℝ) :
    IsSelfAdjoint (A.shortOperator f θ h) := by
  rw [A.short_decompose]
  have he : Toroidal.adj (principal (lift f) (lattice d)) = principal (lift f) (lattice d) := by
    funext j x k
    by_cases h : k = 0 <;> simp [Toroidal.adj,Symbol.principal,h]
  change star (_ + _) = _
  have hs : star (A.shortCoupling θ h) = _ := A.shortCoupling_sa θ h
  erw [star_add,quant_star θ h (principal_nice hf hc).rapidModes,he,hs]

theorem short_compact (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hh : h ≠ 0) :
    IsCompactOperator (A.shortOperator f θ h) := by
  rw [A.short_decompose]
  refine (compact_quant θ hh (principal_nice hf hc).rapidModes).add ?_
  unfold shortCoupling
  induction Finset.Ico 1 (order d) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((compact_quant θ hh ((A.nice i).retained h)).smul (h^i)).add ih

theorem short_reads (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hz : 0 ∉ Icc a b) :
    ∃ S : ℝ → SpectralBand, ∀ h : ℝ, 0 < h →
      (S h).J = Icc a b ∧ Reads (A.shortOperator f θ h) (S h) := by
  suffices hh : ∀ h : ℝ, ∃ S : SpectralBand, 0 < h →
      S.J = Icc a b ∧ Reads (A.shortOperator f θ h) S from Classical.skolem.mp hh
  intro h
  by_cases hh : 0 < h
  · obtain ⟨S,hS⟩ := compact_reads (A.short_compact θ hf hc hh.ne')
      (A.shortOperator_sa θ hf hc h) isClosed_Icc hz
    exact ⟨S,fun _ => hS⟩
  exact ⟨⟨Empty,Empty.elim,∅,∅,fun x => nomatch x⟩,fun h => (hh h).elim⟩

theorem on_basis (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h : ℝ) (i : Index d) :
    A.shortOperator f θ h (basis Unit (lattice d) i) =
      (f (location θ h i) : ℂ) • basis Unit (lattice d) i +
        A.shortCoupling θ h (basis Unit (lattice d) i) := by
  rw [A.short_decompose,add_apply]
  exact congrArg (· + _) (Weyl.principal_diag θ (principal_nice hf hc) h i.1 i.2)

open Compactification

theorem in_window (hb : b < c) (hH : H.val ⁻¹' Iic c ⊆ Metric.ball 0 r)
    (hk : ∀ i : Index d, location θ h i ∉ Metric.ball 0 r →
      A.shortCoupling θ h (basis Unit (lattice d) i) = 0)
    (hs : Reads (A.shortOperator (cut c r H).val θ h) S)
    (hj : S.J = Icc (a-c) (b-c)) :
    Enumerates (A.shortFull H.val θ h) (Icc a b) (unshift c S.read) := by
  let G := cut c r H
  have hc := cut_compact c r H
  refine perturbed_readout (basis Unit (lattice d)) (H.val ∘ location θ h)
    (G.val ∘ location θ h) (A.shortCoupling_sa θ h) (A.shortOperator_sa θ G.smooth hc h)
    (A.on_basis θ G.smooth hc h) ?_ hs ?_
  · intro t ht i
    by_cases hx : location θ h i ∈ Metric.ball 0 r
    · exact Or.inl (cut_eq c r H hx)
    have hu : H.val (location θ h i) > c := lt_of_not_ge (mt (@hH _) hx)
    have ht' := ht.2.trans_lt hb
    exact .inr ⟨(ht'.trans hu).ne', (show t-c < G.val (location θ h i) from
      (sub_neg.mpr ht').trans_le (cut_nonneg hH hx)).ne', hk i hx⟩
  · intro t
    rw [hj,mem_Icc,mem_Icc,sub_le_sub_iff_right,sub_le_sub_iff_right]

theorem covers (H : Batch.FunctionSpace d) (hH : ∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t))
    (b : ℝ) :
    ∃ c r : ℕ, b < c ∧ H.val ⁻¹' Iic c ⊆ Metric.ball 0 r ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ θ : Offset d, ∀ i : Index d, location θ h i ∉ Metric.ball 0 r →
        A.shortCoupling θ h (basis Unit (lattice d) i) = 0 := by
  obtain ⟨K,hK,hs⟩ := A.support
  obtain ⟨c,r,hb,hc,hr⟩ := exists_cover H hH b hK.isBounded
  refine ⟨c,r,hb,hc,?_⟩
  exact Eventually.of_forall fun h θ i hne => hs θ h i (mt (@hr _) hne)

end BerryTabor.Toroidal.RapidModes.Lower
