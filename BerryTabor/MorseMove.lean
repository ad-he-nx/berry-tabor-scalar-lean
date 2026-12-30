module

public import BerryTabor.MorseForm
public import BerryTabor.MorseInverse

@[expose] public section


/-! # Exact local congruence with smooth dependence on the base point -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


variable (H : Hess V)

theorem solve :
    ∃ B : Bil V → Bil V, B 0 = 0 ∧
      ∀ᶠ A in 𝓝 (0 : Bil V), ContDiffAt ℝ ∞ B A ∧ equation H (B A) = A := by
  obtain ⟨e,he,hx,hs⟩ := near_identity
    (.of_forall fun _ => (equation_smooth H).contDiffAt) (equation_zero H) (equation_deriv H)
  have hz : e 0 = 0 := by rw [he,equation_zero]
  have hy : (0 : Bil V) ∈ e.target := hz ▸ e.map_source hx
  refine ⟨e.symm,by simpa only [hz] using e.left_inv hx,?_⟩
  filter_upwards [e.open_target.mem_nhds hy,hs] with A ha h
  exact ⟨h,by rw [← he,e.right_inv ha]⟩

theorem move_deriv {B : V → Bil V} (hs : ContDiffAt ℝ ∞ B 0) (hz : B 0 = 0) :
    HasFDerivAt (fun x => move H (B x) x)
      (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) 0 := by
  have ha : ContDiffAt ℝ ∞ (fun x => displace H (B x)) 0 := by
    exact contDiffAt_const.clm_comp hs
  have hd := (ha.differentiableAt (by simp)).hasFDerivAt
  have hi := hasFDerivAt_id (𝕜 := ℝ) (0 : V)
  have he := hi.add ((hd.clm_apply hi).const_smul (1/2:ℝ))
  convert! he using 1
  ext x
  simp [displace,hz]

variable [CompleteSpace V]

theorem reduce (hs : ∀ x y, H x y = H y x)
    {A : V → Bil V} (ha : ContDiff ℝ ∞ A) (hz : A 0 = 0) :
    ∃ e : OpenPartialHomeomorph V V, (0 : V) ∈ e.source ∧ e 0 = 0 ∧
      HasFDerivAt e (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) 0 ∧
      (∀ᶠ y in 𝓝 (0 : V), ContDiffAt ℝ ∞ e.symm y) ∧
      ∀ᶠ x in 𝓝 (0 : V), ContDiffAt ℝ ∞ e x ∧ H (e x) (e x) = H x x + A x x x := by
  obtain ⟨B,hB,h⟩ := solve H
  have ht := ha.continuous.continuousAt (x := 0)
  have hc : Tendsto A (𝓝 0) (𝓝 0) := by simpa only [hz] using ht.tendsto
  let f := fun x => move H (B (A x)) x
  have hh : ∀ᶠ x in 𝓝 (0 : V), ContDiffAt ℝ ∞ (B ∘ A) x ∧ equation H (B (A x)) = A x := by
    filter_upwards [hc.eventually h] with x hx
    exact ⟨hx.1.comp x ha.contDiffAt,hx.2⟩
  have hf : ∀ᶠ x in 𝓝 (0 : V), ContDiffAt ℝ ∞ f x := by
    filter_upwards [hh] with x hx
    have hu : ContDiffAt ℝ ∞ (fun x => displace H (B (A x))) x :=
      contDiffAt_const.clm_comp hx.1
    exact contDiffAt_id.add (contDiffAt_const.smul (hu.clm_apply contDiffAt_id))
  have hf0 : f 0 = 0 := by simp [f,move]
  have hd := move_deriv H hh.self_of_nhds.1 (by simp [hz,hB])
  obtain ⟨e,he,hx,hi⟩ := near_identity hf hf0 hd
  refine ⟨e,hx,he ▸ hf0,he ▸ hd,hi,?_⟩
  filter_upwards [hh,hf] with x hx hfx
  rw [he]
  refine ⟨hfx,?_⟩
  exact (congruence H hs (B (A x)) x).trans (by rw [hx.2])

end BerryTabor.Morse
