module

public import BerryTabor.RephaseForward

@[expose] public section


/-! # Cutoffs for an exact local transfer -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
open PhaseBridge (Parameter)

variable {d : ℕ} {q p Q P : E d × E d → E d}
    {s t : ℝ} {a : E d × E d} {F : E d → E d}
    {k : ℝ × E d → ℂ} {χ : E d → ℂ} {W : Set (Parameter d ℝ)}
    (G : Generator q p a t) (H : Generator Q P a s)

theorem mask {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ c : X → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ U ∧
      ∀ᶠ u in 𝓝 x, c u = 1 := by
  obtain ⟨f,hf,hc,hi,he⟩ := Critical.smooth_mask (isCompact_singleton (x := x)) (U := U)
    (fun z hz => by rwa [mem_singleton_iff.mp hz])
  let c (u : X) := (f u : ℂ)
  have heq : tsupport c = tsupport f := by
    have hh : Function.support c = Function.support f := by ext; simp [c]
    rw [tsupport,hh]
    rfl
  refine ⟨c,Complex.ofRealCLM.contDiff.comp hf,by rw [HasCompactSupport,heq]; exact hc,
    heq.subset.trans hi,?_⟩
  filter_upwards [he x rfl] with u hu
  simp [c,hu]

theorem box_neighborhood {h : ℝ} {x : E d} {z : E d × E d} {R : Set (Input d)}
    (hr : R ∈ 𝓝 (h,x,z)) :
    ∃ B ∈ 𝓝 (h,x), ∃ Z ∈ 𝓝 z, box B Z ⊆ R := by
  let f (u : (ℝ × E d) × E d × E d) : Input d := (u.1.1,u.1.2,u.2)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨B,hB,Z,hZ,hi⟩ := mem_nhds_prod_iff.mp (hc.continuousAt (x := ((h,x),z)) hr)
  exact ⟨B,hB,Z,hZ,fun u hu => hi (show ((u.1,u.2.1),u.2.2) ∈ B ×ˢ Z from hu)⟩

theorem return_box {h : ℝ} {x : E d} {z : E d × E d} {R : Set (Input d)}
    (hr : R ∈ 𝓝 (h,x,z)) :
    ∃ B ∈ 𝓝 (h,x), ∃ U ∈ 𝓝 (h,x,z), U ⊆ R ∧
      ∀ C ⊆ B, ∀ T ⊆ U, box C ((fun u : Input d => u.2.2) '' T) ⊆ R := by
  obtain ⟨B,hB,Z,hZ,h⟩ := box_neighborhood hr
  refine ⟨B,hB,_,inter_mem hr (continuous_snd.snd.continuousAt hZ),
    inter_subset_left,fun C hC T hT u hu => ?_⟩
  obtain ⟨v,hv,he⟩ := hu.2
  exact h ⟨hC hu.1,he ▸ (show v.2.2 ∈ Z from (hT hv).2)⟩

def good (F : E d → E d) (k : ℝ × E d → ℂ) (χ : E d → ℂ)
    (W : Set (Parameter d ℝ)) (u : Input d) : Prop :=
  let y := project q p t (H.z u.2.2)
  k (u.1,u.2.1) = 1 ∧ χ (site (moved F H.S s) t u) = 1 ∧
  χ y.1 = 1 ∧ tick (project q p t a) 0 y ∈ W

include G in
theorem good_near (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S)
    (hk : ∀ᶠ u in 𝓝 ((0:ℝ),q a), k u = 1)
    (hχ : ∀ᶠ u in 𝓝 (project q p t a).1, χ u = 1)
    (hW : W ∈ 𝓝 0) :
    ∀ᶠ u in 𝓝 (sourcePoint q Q P s a), good (q:=q) (p:=p) (t:=t) H F k χ W u := by
  let r := project q p t a
  let u := sourcePoint q Q P s a
  have hp := G.target.self_of_nhds.1.2.1
  rw [G.source.self_of_nhds] at hp
  have hz := H.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [H.source.self_of_nhds] at hz
  have h₁ : Tendsto (fun v : Input d => (v.1,v.2.1)) (𝓝 u) (𝓝 (0,q a)) :=
    (continuous_fst.prodMk continuous_snd.fst).continuousAt.tendsto
  have h₂ : Tendsto (site (moved F H.S s) t) (𝓝 u) (𝓝 r.1) := by
    rw [show r.1 = _ from (site_graph G H hf hs).symm]
    exact (site_smooth (moved_smooth hf.smooth hs s) t).continuous.continuousAt.tendsto
  have h₃ : Tendsto (fun v : Input d => project q p t (H.z v.2.2)) (𝓝 u) (𝓝 r) :=
    (hp.derivative t).continuousAt.tendsto.comp
      (hz.comp (continuous_snd.snd.continuousAt (x := u)).tendsto)
  have h₄ : Tendsto (tick r 0) (𝓝 r) (𝓝 0) := by
    have hc : Continuous (tick r 0) := by unfold tick; fun_prop
    have he := (hc.continuousAt (x := r)).tendsto
    rw [show tick r 0 r = 0 by unfold tick; rw [sub_self]; rfl] at he
    exact he
  exact (h₁.eventually hk).and ((h₂.eventually hχ).and
    ((((continuous_fst.continuousAt (x := r)).tendsto.comp h₃).eventually hχ).and ((h₄.comp h₃).eventually hW)))

end BerryTabor.Canonical.Transport.Rephase
