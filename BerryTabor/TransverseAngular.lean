module

public import BerryTabor.TransverseSupport
public import BerryTabor.MaslovFresnel
public import BerryTabor.CanonicalAngleFourier

@[expose] public section


/-! # Exact angular transform of the mixed physical integral

The two auxiliary variables and the physical position are integrated
in their original coordinates. The two shears may differ. The coefficient
is smooth jointly in h and the two actions, through h = 0.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ}

abbrev Variables (d : ℕ) := PhaseBridge.Parameter d (ℝ × E d)
abbrev Data (d : ℕ) := Variables d × (E d × E d)

def index (y : E d × E d) (u : Input d) : Variables d :=
  ((u.2.1,u.2.2.2) - y,u.1,u.2.2.1 - y.2)

def restoreInput (y : E d × E d) (v : Variables d) : Input d :=
  (v.2.1,y.1 + v.1.1,y.2 + v.2.2,y.2 + v.1.2)

def restoreAction (y : E d × E d) (v : Variables d) : Actions d :=
  ((v.2.1,y.2 + v.2.2,y.2 + v.1.2),y.1 + v.1.1)

def clock (d : ℕ) : Variables d →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (E d)).comp (ContinuousLinearMap.snd ℝ _ _)

theorem index_smooth (y : E d × E d) : ContDiff ℝ ∞ (index y) := by
  unfold index
  fun_prop

theorem restore_index (y : E d × E d) (x : Input d) : restoreInput y (index y x) = x := by
  simp [index,restoreInput,add_sub_cancel]

theorem index_compact (y : E d × E d) {b : Variables d → ℂ} (hb : HasCompactSupport b) :
    HasCompactSupport (b ∘ index y) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hb.image (show Continuous (restoreInput y) by unfold restoreInput; fun_prop)) ?_
  exact fun x hx => ⟨index y x,subset_closure hx,restore_index y x⟩

theorem index_support (y : E d × E d) {b : Variables d → ℂ}
    (hb : HasCompactSupport b) {V : Set (Actions d)} (hi : tsupport b ⊆ restoreAction y ⁻¹' V) :
    tsupport (rotate (b ∘ index y)) ⊆ V := by
  have hc : Continuous (restoreAction y) := by unfold restoreAction; fun_prop
  refine (closure_minimal ?_ (hb.image hc).isClosed).trans (image_subset_iff.mpr hi)
  intro x hx
  let u := (x.1.1,x.2,x.1.2.1,x.1.2.2)
  exact ⟨index y u,subset_closure hx,by simp [u,restoreAction,index,add_sub_cancel]⟩

variable {q p Q P : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator Q P a s) (F : E d → E d)

def mixed (A : Data d → ℂ) (h : ℝ) (I J : E d) :=
  ∫ η : E d, ∫ r : E d × E d, A (index (project q p t a) (h,η,I,J),r) *
    Bilinear.oscillation h (phase H.S s (F r.1,r.2,J) - phase G.S t (r.1,η,I))

theorem mixed_eq (A : Data d → ℂ) (h : ℝ) (I J : E d) :
    mixed G H F A h I J =
    ∫ η : E d, let u := index (project q p t a) (h,η,I,J);
                physical G H F (Morse.slice A u) u.1 I h := by
  unfold mixed
  apply integral_congr_ae
  filter_upwards with η
  simp only [physical,index,add_sub_cancel,Morse.slice]
  rfl

theorem angular_exact (hf : Change q p Q P a F) (hg : ContDiff ℝ ∞ G.S)
    (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H) :
    ∃ B ∈ 𝓝 ((0 : Variables d),center q Q P s a),
    ∃ σ : Fin (d+d) → ℝ, (∀ i, σ i = -1 ∨ σ i = 1) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
    ∀ A : Data d → ℂ, tsupport A ⊆ B → ContDiff ℝ ∞ A →
    ∃ b : Actions d → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      b ((0,a.2,a.2),a.1) = ρ • A (0,center q Q P s a) ∧
      ∀ h : ℝ, 0 < h → ∀ I J, mixed G H F A h I J =
        (h:ℂ)^d * (Circle.exp (Real.pi/4 * ∑ i, σ i) : ℂ) * angularIntegral b h I J := by
  let y := project q p t a
  obtain ⟨c,hc⟩ := angle_chart hg G.target
  have hm : restoreAction y 0 = marker y := by simp [restoreAction,marker]
  have hv : restoreAction y ⁻¹' c.domain ∈ 𝓝 (0 : Variables d) :=
    (show Continuous (restoreAction y) by unfold restoreAction; fun_prop).continuousAt.preimage_mem_nhds
      (c.domain_open.mem_nhds (hm.symm ▸ hc))
  obtain ⟨D,hD,σ,hσ,ρ,hρ,hE⟩ := exact_physical G H F hf hs ha (clock d) hv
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
  refine ⟨D,hD,σ,hσ,_,mul_pos hd hρ,fun A hsub hA => ?_⟩
  obtain ⟨b,hb,hb',hi,h0,herr⟩ := hE A hsub hA
  obtain ⟨f,hf₁,hf₂,he,hf₃⟩ := angular (q := q) (p := p) (z := G.z) (t := t) c hg
    (hb.comp (index_smooth y)) (index_compact y hb') (index_support y hb' hi)
  refine ⟨f,hf₁,hf₂,?_,fun h hh I J => ?_⟩
  · have hlead := hf₃ _ hc G.target.self_of_nhds
    rw [G.source.self_of_nhds,Function.comp_apply] at hlead
    have hzero : index y (0,y.1,y.2,y.2) = 0 := by simp [index]
    rw [hzero,h0,smul_smul] at hlead
    exact hlead
  rw [← he,← Maslov.fresnel σ hσ hh,mixed_eq,pairedIntegral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  let u := index y (h,η,I,J)
  have he' := herr u I (show 0 < clock d u from hh)
  have hi' : project q p t a + u.1 = (η,J) := add_sub_cancel _ _
  rw [PhaseBridge.residual,hi'] at he'
  exact he'

end BerryTabor.Canonical.Transport
