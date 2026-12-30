module

public import BerryTabor.RephaseOpen

@[expose] public section


/-!
# Comparing regular action maps in one physical cotangent chart

The inverse function theorem applies before any choice of generating
shears. Composing one canonical map with the local inverse of another
gives a canonical change of the lifted action and angle variables.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p Q P : E d × E d → E d} {a b : E d × E d}
    {H : E d × E d → E d × E d}

theorem transition_canonical (ha : CanonicalAt q p a) (hb : CanonicalAt Q P (H a))
    (hs : ContDiffAt ℝ ∞ H a) (hq : q =ᶠ[𝓝 a] Q ∘ H) (hp : p =ᶠ[𝓝 a] P ∘ H) :
    CanonicalAt (fun z => (H z).1) (fun z => (H z).2) a := by
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have he := ha.2.2
  rw [hq.fderiv_eq,hp.fderiv_eq,
    fderiv_comp _ (hb.1.differentiableAt (by simp)) hd.differentiableAt,
    fderiv_comp _ (hb.2.1.differentiableAt (by simp)) hd.differentiableAt] at he
  refine ⟨hs.fst,hs.snd,fun v w => ?_⟩
  rw [hd.fst.fderiv,hd.snd.fderiv]
  exact (hb.2.2 (fderiv ℝ H a v) (fderiv ℝ H a w)).symm.trans (he v w)

theorem transition (ha : ∀ᶠ z in 𝓝 a, CanonicalAt q p z)
    (hb : ∀ᶠ z in 𝓝 b, CanonicalAt Q P z) (hq : q a = Q b) (hp : p a = P b) :
    ∃ H : E d × E d → E d × E d, H a = b ∧
      (∀ᶠ z in 𝓝 a, CanonicalAt (fun z => (H z).1) (fun z => (H z).2) z) ∧
      (∀ᶠ z in 𝓝 a, q z = Q (H z) ∧ p z = P (H z)) := by
  let f (z : E d × E d) := (q z,p z)
  let g (z : E d × E d) := (Q z,P z)
  have heq : f a = g b := Prod.ext hq hp
  have h := hb.self_of_nhds
  let T := (LinearEquiv.ofBijective _ (symplectic_bijective h.2.2)).toContinuousLinearEquiv
  have hs : ∀ᶠ u in 𝓝 b, ContDiffAt ℝ ∞ g u := hb.mono fun _ hv => hv.1.prodMk hv.2.1
  have hd : HasFDerivAt g T.toContinuousLinearMap b :=
    ((h.1.differentiableAt (by simp)).hasFDerivAt).prodMk
      (h.2.1.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e,he,hx,hi⟩ := near_equiv hs hd
  have hy : g b ∈ e.target := by rw [← he]; exact e.map_source hx
  have ht := (e.continuousAt_symm hy).tendsto
  rw [show e.symm (g b) = b by rw [← he,e.left_inv hx]] at ht
  have hf : Tendsto f (𝓝 a) (𝓝 (g b)) := by
    rw [← heq]
    exact (ha.self_of_nhds.1.continuousAt.prodMk_nhds ha.self_of_nhds.2.1.continuousAt)
  let H := e.symm ∘ f
  have hH : H a = b := by unfold H; rw [Function.comp_apply,heq,← he,e.left_inv hx]
  have hi' : ∀ᶠ z in 𝓝 a, q z = Q (H z) ∧ p z = P (H z) := by
    filter_upwards [hf.eventually (e.open_target.eventually_mem hy)] with z hz
    have hh := e.right_inv hz
    rw [he] at hh
    exact ⟨congrArg Prod.fst hh.symm,congrArg Prod.snd hh.symm⟩
  refine ⟨H,hH,?_,hi'⟩
  filter_upwards [ha,hf.eventually hi,(ht.comp hf).eventually hb,hi'.eventually_nhds] with z hz hu hv hw
  exact transition_canonical hz hv (hu.comp _ (hz.1.prodMk hz.2.1))
    (hw.mono fun _ hy => hy.1) (hw.mono fun _ hy => hy.2)

end BerryTabor.Canonical.Transport.Rephase
