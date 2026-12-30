module

public import BerryTabor.RephaseTrace

@[expose] public section


/-!
# Exact transfer of an individual packet in common configuration coordinates

The correcting envelope is compactly supported in the prescribed source
collar and agrees with the original on the whole h = 0 slice. The
identity holds for every h > 0 and every real action.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {q p Q P : E d × E d → E d}
    {s t : ℝ} {a : E d × E d} {F : E d → E d} {L R : Set (Input d)}
    (G : Generator q p a t) (H : Generator Q P a s)

set_option maxHeartbeats 600000 in
theorem transfer (hf : Change q p Q P a F) (hg : ContDiff ℝ ∞ G.S)
    (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H)
    (hl : L ∈ 𝓝 (focus q p t a)) (hr : R ∈ 𝓝 (sourcePoint q Q P s a)) :
    ∃ U ∈ 𝓝 (sourcePoint q Q P s a), U ⊆ R ∧
      ∀ A : Input d → ℂ, ContDiff ℝ ∞ A → HasCompactSupport A → tsupport A ⊆ U →
      ∃ B C : Input d → ℂ,
        ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧ tsupport B ⊆ L ∧
        ContDiff ℝ ∞ C ∧ HasCompactSupport C ∧ tsupport C ⊆ R ∧
        RawTrace G H F A B ∧ (∀ y : Point d, C (0,y) = A (0,y)) ∧
        ∀ h : ℝ, 0 < h → ∀ J x, state G.S t B h J x = emit (moved F H.S s) C h J x := by
  let r := project q p t a
  obtain ⟨K,hK,V,hV,hL⟩ := expand_neighborhood r (x := q a) hl
  obtain ⟨Y,hY,D,hD,W,hW,ρ,hρ,hE⟩ := forward G H hf hs ha hV
  obtain ⟨M,hM,T,hT,htr,hC⟩ := return_box (h:=0) (x:=q a) (z:=project Q P s a) hr
  obtain ⟨k,hk,hkc,hki,hk1⟩ := mask (inter_mem hK hM)
  obtain ⟨χ,hχ,hχc,hχi,hχ1⟩ := mask hY
  have hn := good_near G H hf hs hk1 hχ1 hW
  refine ⟨_,inter_mem (inter_mem hT hD) hn,fun _ hu => htr hu.1.1,?_⟩
  intro A hA hAc hAi
  obtain ⟨b,hb,hbc,hbi,h0,hv⟩ := hE χ hχi hχ A (fun _ hu => (hAi hu).1.2) hA
  obtain ⟨C,hc,hcc,hci,he,ht⟩ := exact_return hg (moved_smooth hf.smooth hs s)
    hA hAc hk hkc hχ hχc G.pos
  let z := multiplier q p Q P s t a
  refine ⟨expand r z k b,C,expand_smooth r z hk hb,expand_compact r z hkc hbc,
    hL z k (hki.trans inter_subset_left) b (hbi.trans inter_subset_left),
    hc,hcc,hci.trans (hC _ (hki.trans inter_subset_right) _ (fun _ hu => (hAi hu).1.1)),
    trace_of_expand G H (fun _ hu => (hAi hu).2) hρ (hbi.trans inter_subset_right) h0,?_,?_⟩
  · intro y
    rw [he]
    by_cases hz : A (0,y) = 0
    · rw [hz,mul_zero]
    have hu := (hAi (subset_closure hz)).2
    rw [hu.1,hu.2.1,one_mul,one_mul]
  intro h hh J x
  exact (forward_state G H F hv k hh J x).symm.trans (ht h hh J x)

end BerryTabor.Canonical.Transport.Rephase
