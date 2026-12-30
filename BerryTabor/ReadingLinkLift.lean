module

public import BerryTabor.PhaseBridgeOverlap
public import BerryTabor.ReadingLinkGraph

@[expose] public section


/-!
# A lattice reading from a shared primitive

Two matching source points may use different angular lifts. The offset
need only have a constant character on the relevant translations.
No stationary phase or integral estimates occur in this criterion.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Integral
open Set Filter Topology Stationary Toroidal
open Rare.Box (Label)
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {q p Q P Q' P' : E d × E d → E d} {t s : ℝ} {a b : E d × E d}
    (G : Patch q p a t) (H : Patch Q' P' b s)
    {F : E d → E d} {u : Arena d} {δ : E d} {θ : Offset d}
    {S : E d × E d → ℝ} {χ : ℂ}

def ConstantTwist (θ : Offset d) (δ : E d) (χ : ℂ) : Prop :=
  ∀ (h : ℝ), 0 < h → ∀ z : Label d,
    PhaseBridge.oscillation h (⟪Polar.actionPoint θ h z,δ⟫ + 0) = χ

theorem zero_twist (θ : Offset d) : ConstantTwist θ 0 1 := by
  intro h _ z
  simp [PhaseBridge.oscillation]

theorem translated_wave (hχ : ConstantTwist θ δ χ) (u : Arena d) (hu : sampled θ u) :
    Nonstationary.wave (slice (delta (phase G.S t) (moved F H.S s)) u.1) u.1.1 u.2 =
      χ * Bilinear.oscillation u.1.1
        (phase (PhaseBridge.adjusted H.S δ 0) s (F u.2.2.1,rightMixed u) -
          phase G.S t (u.2.2.1,leftMixed u)) := by
  obtain ⟨hh,z,w,_,hz⟩ := hu
  rw [wave_delta]
  have he : moved F H.S s (u.2.2.1,rightMixed u) - phase G.S t (u.2.2.1,leftMixed u) =
      (⟪u.1.2.2,δ⟫ + 0) + (phase (PhaseBridge.adjusted H.S δ 0) s (F u.2.2.1,rightMixed u) -
          phase G.S t (u.2.2.1,leftMixed u)) := by
    simp only [moved,Function.comp_apply,change,rightMixed,phase,PhaseBridge.adjusted]
    ring
  have hc : PhaseBridge.oscillation u.1.1 (⟪u.1.2.2,δ⟫ + 0) = χ := by
    rw [hz]; exact hχ _ hh _
  rw [he]
  change PhaseBridge.oscillation _ _ = _
  rw [PhaseBridge.oscillation_add,hc]
  rfl

theorem reading_of_match
    (hy : leftMixed u ∈ G.D) (hz : rightMixed u ∈ H.D)
    (ht : u.1.1 = 0) (hx : u.2.2.1 = q (G.z (leftMixed u)))
    (hr : H.z (rightMixed u) = G.z (leftMixed u) + (δ,0))
    (hf : Change q p Q P (G.z (leftMixed u)) F)
    (hm : PhaseBridge.Match Q P Q' P' (G.z (leftMixed u)) δ)
    (hG : Deck.Aligned G S) (hH : Deck.Aligned H S)
    (hS : S (H.z (rightMixed u)) = S (G.z (leftMixed u)))
    (hχ : ConstantTwist θ δ χ) :
    Nonempty (Reading θ (delta (phase G.S t) (moved F H.S s)) u) := by
  let x := G.z (leftMixed u)
  let L := PhaseBridge.recenterAt G hy (rfl : G.z (leftMixed u) = x)
  let R := PhaseBridge.recenterAt H hz hr
  let K := PhaseBridge.liftGenerator R hm 0
  have ha : SamePrimitive L K := by
    apply primitive_change L K hf
    unfold K R L
    rw [PhaseBridge.lift_action,PhaseBridge.aligned_action G hy rfl hG,
      PhaseBridge.aligned_action H hz hr hH]
    rw [hr] at hS
    rw [hS,Prod.fst_add,Prod.snd_add,add_zero,inner_add_left,real_inner_comm δ]
    ring
  let U : Overlap d := ⟨q,p,Q,P,x,t,s,L,K,F,hf,G.smooth,
    PhaseBridge.lift_smooth R hm 0 H.smooth,ha⟩
  have hl : project q p t x = leftMixed u := (G.good _ hy).1.2.2.1
  have hv : project Q P s x = rightMixed u := by
    unfold x
    rw [hm.projects,← hr]
    exact (H.good _ hz).1.2.2.1
  have hi : x.2 = u.1.2.1 := (congrArg Prod.snd hl : (project q p t x).2 = _)
  have hj : x.2 = u.1.2.2 := (congrArg Prod.snd hv : (project Q P s x).2 = _)
  have hk : Q x + s • P x = u.2.2.2 := congrArg Prod.fst hv
  refine ⟨⟨U,?_,fun _ => χ,contDiff_const,?_⟩⟩
  · change encode (project q p t x) u = (0,center q Q P s x)
    rw [hl]
    change ((((u.2.1,u.1.2.2) - (u.2.1,u.1.2.1)),u.1.1,u.1.2.1-u.1.2.1),u.2.2) = _
    rw [← hj,← hi,ht,sub_self,sub_self]
    exact Prod.ext rfl (Prod.ext hx hk.symm)
  exact Eventually.of_forall (fun v hv => translated_wave G H (F := F) hχ v hv)

end BerryTabor.Canonical.Transport.Integral
