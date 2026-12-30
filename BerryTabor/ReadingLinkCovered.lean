module

public import BerryTabor.ReadingLinkLift

@[expose] public section


/-!
# Coverage from intersection geometry

The matching hypothesis is checked on the original canonical images.
It contains no hypothesis about stationary points of a product phase,
local oscillatory identities, or arbitrary amplitude functions.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Integral
open Set Filter Topology Stationary Toroidal
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {q p Q P : E d × E d → E d} {t s : ℝ} {a b : E d × E d}
    (G : Patch q p a t) (H : Patch Q P b s)
    (F : E d → E d) (θ : Offset d) (S : E d × E d → ℝ)

def Joined : Prop :=
  ∀ y ∈ G.D, ∀ z ∈ H.D, F (q (G.z y)) = Q (H.z z) →
    covector F (q (G.z y)) (P (H.z z)) = p (G.z y) →
    ∃ (δ : E d) (χ : ℂ) (Q₀ P₀ : E d × E d → E d),
      H.z z = G.z y + (δ,0) ∧ Change q p Q₀ P₀ (G.z y) F ∧
      PhaseBridge.Match Q₀ P₀ Q P (G.z y) δ ∧ S (H.z z) = S (G.z y) ∧
      ConstantTwist θ δ χ

theorem joined_single
    (hc : ∀ y ∈ G.D, Change q p Q P (G.z y) F)
    (hinj : Set.InjOn (fun x => (Q x,P x)) (G.z '' G.D ∪ H.z '' H.D)) :
    Joined G H F θ S := by
  intro y hy z hz hq hp
  have he := hc y hy
  have h := he.lifted.self_of_nhds
  have ht : covector F (q (G.z y)) (P (G.z y)) = p (G.z y) := by
    apply ext_inner_right ℝ
    intro w
    rw [covector_apply,h.2]
  have hi : Function.Surjective (fderiv ℝ F (q (G.z y))) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ F (q (G.z y))).toLinearMap)).mp
      he.regular.self_of_nhds
  have hv : P (H.z z) = P (G.z y) := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨v,rfl⟩ := hi w
    rw [← covector_apply,← covector_apply,hp,ht]
  have hx : H.z z = G.z y :=
    hinj (Or.inr ⟨z,hz,rfl⟩) (Or.inl ⟨y,hy,rfl⟩) (Prod.ext (hq.symm.trans h.1) hv)
  refine ⟨0,1,Q,P,by rw [show ((0:E d), (0:E d)) = (0:E d × E d) from rfl,add_zero]; exact hx,he,?_,congrArg S hx,zero_twist θ⟩
  constructor <;> filter_upwards with x <;> rw [show ((0:E d), (0:E d)) = (0:E d × E d) from rfl,add_zero]

theorem covered_of_joined (hf : ContDiff ℝ ∞ F)
    (hG : Deck.Aligned G S) (hH : Deck.Aligned H S) (hJ : Joined G H F θ S)
    {A : Arena d → ℂ}
    (hs : ∀ u ∈ tsupport A, leftMixed u ∈ G.D ∧ rightMixed u ∈ H.D) :
    Covered θ (delta (phase G.S t) (moved F H.S s)) A := by
  intro u hu hstat
  obtain ⟨hy,hz⟩ := hs _ hu
  obtain ⟨hx,hq,hp⟩ := graph_native G H hf hstat hy hz
  obtain ⟨δ,χ,Q₀,P₀,hr,hc,hm,he,ht⟩ := hJ _ hy _ hz hq hp
  exact reading_of_match G H hy hz hstat.1 hx hr hc hm hG hH he ht

def OnPatch (A : Input d → ℂ) := ∀ v ∈ tsupport A, v.2.2 ∈ G.D

theorem product_covered (hf : ContDiff ℝ ∞ F)
    (hG : Deck.Aligned G S) (hH : Deck.Aligned H S) (hJ : Joined G H F θ S)
    {A B : Input d → ℂ} (ha : OnPatch G A) (hb : OnPatch H B) :
    Covered θ (delta (phase G.S t) (moved F H.S s)) (product A B t s) := by
  apply covered_of_joined G H F θ S hf hG hH hJ
  intro u hu
  obtain ⟨hl,hr⟩ := product_supported hu
  exact ⟨ha _ hl,hb _ hr⟩

end BerryTabor.Canonical.Transport.Integral
