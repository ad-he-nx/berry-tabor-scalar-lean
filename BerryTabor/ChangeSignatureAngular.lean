module

public import BerryTabor.ChangeSignatureExact
public import BerryTabor.TransverseAngular

@[expose] public section


/-!
# Exact angular integral after correction of both chart phases

We transport the calibrated integral through the compact support
localization and angular change of variables from TransverseSupport
and TransverseAngular. The smooth angular output has positive principal
coefficient. The equality holds for all positive h and both actions.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace ComplexConjugate
open PhaseBridge (Parameter residual local_pull oscillation)
variable {d : ℕ} {q p Q P : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator Q P a s) (F : E d → E d)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem corrected_physical (U₀ : Circle) (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S)
    (ha : SamePrimitive G H) (τ : Parameter d Z →L[ℝ] ℝ)
    {V : Set (Parameter d Z)} (hV : V ∈ 𝓝 0) :
    ∃ B ∈ 𝓝 ((0 : Parameter d Z),center q Q P s a),
    ∃ ρ : ℝ, 0 < ρ ∧
    ∀ A : Parameter d Z × (E d × E d) → ℂ, tsupport A ⊆ B → ContDiff ℝ ∞ A →
    ∃ b : Parameter d Z → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ V ∧
      b 0 = ρ • A (0,center q Q P s a) ∧
      ∀ u, ∀ I : E d, 0 < τ u →
        conj (Inertia.corrected U₀ q p t a : ℂ) * (Inertia.corrected U₀ Q P s a : ℂ) *
          physical G H F (Morse.slice A u) u.1 I (τ u) =
          (τ u : ℂ)^d * (b u * oscillation (τ u) (residual G u.1 I)) := by
  obtain ⟨D,hD,U,hU,ρ,hρ,hE⟩ := corrected_exact_local G H F (Bilinear.split d) Z U₀ hf hs ha τ
  obtain ⟨B,hB,hA⟩ := local_pull (rebase_left G (Z := Z) Q P s)
    (rebase_smooth G H) (retract_continuous G H) hD
  have he : rebase G (Z := Z) Q P s 0 = (0,center q Q P s a) := by
    change ((0 : Parameter d Z), point G Q P s 0 + Bilinear.split d 0) = _
    rw [point_zero,map_zero,add_zero]
  rw [he] at hB
  have hu := mem_of_mem_nhds hU
  obtain ⟨χ,hχ,hc,hi,h1⟩ := Critical.smooth_mask (isCompact_singleton (x := (0 : Parameter d Z)))
    (U := U ∩ V) (by intro x hx; rw [mem_singleton_iff.mp hx]; exact inter_mem hU hV)
  have hc' : χ =ᶠ[𝓝 0] 1 := h1 _ rfl
  have hB' : {x : Parameter d Z × (E d × E d) | χ x.1 = 1} ∈
      𝓝 (0,center q Q P s a) := by
    have hp : Tendsto (@Prod.fst (Parameter d Z) (E d × E d)) (𝓝 (0,center q Q P s a)) (𝓝 0) :=
      continuous_fst.continuousAt.tendsto
    exact hp.eventually hc'
  refine ⟨_,inter_mem hB hB',ρ 0,(hρ _ hu).1,fun A hsub hd => ?_⟩
  obtain ⟨hf',hi',ha'⟩ := hA A (hsub.trans inter_subset_left) hd
  obtain ⟨b,hb,h0,herr⟩ := hE _ hf' hi' ha'
  refine ⟨χ • b,hχ.smul hb,hc.smul_right,?_,?_,?_⟩
  · exact (tsupport_smul_subset_left _ _).trans (hi.trans inter_subset_right)
  · rw [Pi.smul_apply',hc'.self_of_nhds,Pi.one_apply,one_smul,h0 _ hu (map_zero τ)]
    change _ • A (rebase G (Z := Z) Q P s 0) = _
    rw [he]
  intro u I ht
  rw [Pi.smul_apply']
  by_cases hh : χ u = 1
  · have hm : u ∈ U := (hi (subset_closure (show u ∈ Function.support χ from
      (show χ u ≠ 0 by rw [hh]; norm_num)))).1
    rw [hh,one_smul,← rebase_integral G H F A u I (τ u)]
    exact herr u hm I ht
  have hz : Morse.slice A u = 0 := by
    ext x
    exact image_eq_zero_of_notMem_tsupport (f := A) (x := (u,x)) (fun hx => hh (hsub hx).2)
  have hz' : physical G H F (Morse.slice A u) u.1 I (τ u) = 0 := by simp [hz,physical]
  by_cases hm : u ∈ U
  · have hx := herr u hm I ht
    rw [rebase_integral,hz',mul_zero] at hx
    rw [hz',mul_zero,Complex.real_smul,mul_assoc, mul_left_comm _ (χ u : ℂ),← hx,mul_zero]
  have hχ0 : χ u = 0 := image_eq_zero_of_notMem_tsupport fun hx => hm (hi hx).1
  rw [hz',mul_zero,hχ0,zero_smul,zero_mul,mul_zero]

theorem corrected_angular (U₀ : Circle) (hf : Change q p Q P a F) (hg : ContDiff ℝ ∞ G.S)
    (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H) :
    ∃ B ∈ 𝓝 ((0 : Variables d),center q Q P s a),
    ∃ ρ : ℝ, 0 < ρ ∧
    ∀ A : Data d → ℂ, tsupport A ⊆ B → ContDiff ℝ ∞ A →
    ∃ b : Actions d → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      b ((0,a.2,a.2),a.1) = ρ • A (0,center q Q P s a) ∧
      ∀ h : ℝ, 0 < h → ∀ I J,
        conj (Inertia.corrected U₀ q p t a : ℂ) * (Inertia.corrected U₀ Q P s a : ℂ) *
          mixed G H F A h I J =
        (h:ℂ)^d * angularIntegral b h I J := by
  let y := project q p t a
  obtain ⟨c,hc⟩ := angle_chart hg G.target
  have hm : restoreAction y 0 = marker y := by simp [restoreAction,marker]
  have hv : restoreAction y ⁻¹' c.domain ∈ 𝓝 (0 : Variables d) :=
    (show Continuous (restoreAction y) by unfold restoreAction; fun_prop).continuousAt.preimage_mem_nhds
      (c.domain_open.mem_nhds (hm.symm ▸ hc))
  obtain ⟨D,hD,ρ,hρ,hE⟩ := corrected_physical G H F U₀ hf hs ha (clock d) hv
  have hd : 0 < c.density ((0,a.2,a.2),a.1) := by
    have hu : c.e (marker y) = ((0,a.2,a.2),a.1) := by
      rw [c.eqn,Fiber.total,angle_first G.target.self_of_nhds,G.source.self_of_nhds]
      rfl
    have hh : c.e (marker y) ∈ c.D := by
      obtain ⟨w,hw,he⟩ := hc
      rwa [← he,c.e.right_inv (c.target hw)]
    rw [hu] at hh
    rw [Fiber.Chart.density,c.transverse_eq hh]
    exact abs_pos.mpr (c.det_ne_zero hh)
  refine ⟨D,hD,_,mul_pos hd hρ,fun A hsub hA => ?_⟩
  obtain ⟨b,hb,hb',hi,h0,herr⟩ := hE A hsub hA
  obtain ⟨f,hf₁,hf₂,he,hf₃⟩ := angular (q := q) (p := p) (z := G.z) (t := t) c hg
    (hb.comp (index_smooth y)) (index_compact y hb') (index_support y hb' hi)
  refine ⟨f,hf₁,hf₂,?_,fun h hh I J => ?_⟩
  · have hlead := hf₃ _ hc G.target.self_of_nhds
    rw [G.source.self_of_nhds,Function.comp_apply] at hlead
    have hzero : index y (0,y.1,y.2,y.2) = 0 := by simp [index]
    rw [hzero,h0,smul_smul] at hlead
    exact hlead
  rw [← he,mixed_eq,pairedIntegral,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  let u := index y (h,η,I,J)
  have he' := herr u I (show 0 < clock d u from hh)
  have hi' : project q p t a + u.1 = (η,J) := add_sub_cancel _ _
  rw [PhaseBridge.residual,hi'] at he'
  exact he'

end BerryTabor.Canonical.Transport
