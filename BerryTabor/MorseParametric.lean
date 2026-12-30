module

public import BerryTabor.MorseParameter

@[expose] public section


/-! # The smooth Morse lemma with parameters and fixed critical section -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ P]


variable (H : Hess V)

def straighten (B : P × V → Bil V) (z : P × V) := (z.1,move H (B z) z.2)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem straighten_deriv {B : P × V → Bil V} (hs : ContDiffAt ℝ ∞ B 0) (hz : B 0 = 0) :
    HasFDerivAt (straighten H B)
      (ContinuousLinearEquiv.refl ℝ (P × V) : (P × V) →L[ℝ] P × V) 0 := by
  have ha : ContDiffAt ℝ ∞ (fun x => displace H (B x)) 0 := contDiffAt_const.clm_comp hs
  have hd := (ha.differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ P V) 0 := hasFDerivAt_fst
  have hj : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ P V) 0 := hasFDerivAt_snd
  have he := hi.prodMk (hj.add ((hd.clm_apply hj).const_smul (1/2:ℝ)))
  convert! he using 1
  ext x <;> simp [displace,hz]

variable {f : P × V → ℝ}

theorem parameter_normal (hf : ContDiff ℝ ∞ f)
    (hc : ∀ᶠ p in 𝓝 0, fderiv ℝ (slice f p) 0 = 0)
    (hh : H.toContinuousLinearMap = (1/2:ℝ) • fderiv ℝ (fderiv ℝ (slice f 0)) 0) :
    ∃ e : OpenPartialHomeomorph (P × V) (P × V), (0 : P × V) ∈ e.source ∧ e 0 = 0 ∧
      (∀ z, (e z).1 = z.1) ∧ (∀ p, e (p,0) = (p,0)) ∧
      (∀ᶠ y in 𝓝 (0 : P × V), ContDiffAt ℝ ∞ e.symm y) ∧
      ∀ᶠ x in 𝓝 (0 : P × V), ContDiffAt ℝ ∞ e x ∧ f x = f (x.1,0) + H (e x).2 (e x).2 := by
  let A : P × V → Bil V := fun x => along (along f) x - H.toContinuousLinearMap
  have ha : ContDiff ℝ ∞ A := (smooth_along (smooth_along hf)).sub contDiff_const
  have hz : A 0 = 0 := by
    change step (step (slice f 0)) 0 - H.toContinuousLinearMap = 0
    rw [step_zero,step_deriv (smooth_slice hf _),hh,sub_self]
  have hs : ∀ x y, H x y = H y x := by
    intro x y
    have he := ((smooth_slice hf 0).contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) x y
    change H.toContinuousLinearMap x y = H.toContinuousLinearMap y x
    simp only [hh,smul_apply,he]
  obtain ⟨B,hB,h⟩ := solve H
  have ht : Tendsto A (𝓝 0) (𝓝 0) := by
    simpa only [hz] using (ha.continuous.continuousAt (x := 0)).tendsto
  let g := straighten H (B ∘ A)
  have he : ∀ᶠ z in 𝓝 (0 : P × V), ContDiffAt ℝ ∞ (B ∘ A) z ∧ equation H (B (A z)) = A z := by
    filter_upwards [ht.eventually h] with z hz
    exact ⟨hz.1.comp z ha.contDiffAt,hz.2⟩
  have hg : ∀ᶠ z in 𝓝 (0 : P × V), ContDiffAt ℝ ∞ g z := by
    filter_upwards [he] with z hz
    have hu : ContDiffAt ℝ ∞ (fun z => displace H (B (A z))) z :=
      contDiffAt_const.clm_comp hz.1
    exact contDiffAt_fst.prodMk (contDiffAt_snd.add (contDiffAt_const.smul (hu.clm_apply contDiffAt_snd)))
  have hg0 : g 0 = 0 := by simp [g,straighten,move]
  have hd := straighten_deriv H he.self_of_nhds.1 (by simp [hz,hB])
  obtain ⟨e,he',hx,hi⟩ := near_identity hg hg0 hd
  refine ⟨e,hx,he' ▸ hg0,by rw [he']; exact fun _ => rfl,?_,hi,?_⟩
  · rw [he']
    simp [g,straighten,move]
  filter_upwards [he,hg, (continuous_fst.tendsto (0 : P × V)).eventually hc] with z hz hg hc
  rw [he']
  refine ⟨hg,?_⟩
  change f z = f (z.1,0) + H (move H (B (A z)) z.2) (move H (B (A z)) z.2)
  rw [congruence H hs,hz.2,parameter_taylor hf z.1 z.2 hc]
  simp [A,sub_apply]

end BerryTabor.Morse
