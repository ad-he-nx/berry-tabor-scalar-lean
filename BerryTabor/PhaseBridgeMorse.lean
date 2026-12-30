module

public import BerryTabor.PhaseBridgeShift
public import BerryTabor.MorseUniformChart

@[expose] public section


/-!
# A joint Morse chart for the off-diagonal cross product

For two generating patches of a common canonical map at the same
source, the signed quadratic form can be fixed independently of the
mixed position and both actions. This applies even when the ordinary
projection to the configuration space is singular at the source.
-/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p : V × V → V} {s t : ℝ} {a : V × V}
    (G : Generator q p a t) (H : Generator q p a s)
    {m : ℕ} (e : E m ≃L[ℝ] (V × V))

theorem joint [FiniteDimensional ℝ V] (hs : ContDiff ℝ ∞ H.S) :
    ∃ f : (V × V) × E m → ℝ, ContDiff ℝ ∞ f ∧
      f =ᶠ[𝓝 0] recentered G H e ∧ Nonempty (Morse.Joint f) := by
  obtain ⟨f,hf,he,hc,D,hD⟩ := extended G H e hs
  exact ⟨f,hf,he,Morse.joint_exists D hf hc hD⟩

theorem joint_euclidean {d : ℕ} {q p : E d × E d → E d} {a : E d × E d}
    (G : Generator q p a t) (H : Generator q p a s)
    (hs : ContDiff ℝ ∞ H.S) :
    ∃ (e : E (d+d) ≃L[ℝ] (E d × E d)) (f : (E d × E d) × E (d+d) → ℝ),
      ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 0] recentered G H e ∧ Nonempty (Morse.Joint f) :=
  ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [E]), joint G H _ hs⟩

/-- Raw difference of the two generating phases in centered physical
and second-mixed integration variables. -/
def difference (v : V × V) (I : V) (w : E m) : ℝ :=
  let u := project q p t a + v
  let b := center q p s (G.z u) + e w
  phase H.S s (b.1,b.2,u.2) - phase G.S t (b.1,u.1,I)

def residual (v : V × V) (I : V) : ℝ :=
  let u := project q p t a + v
  G.S u - G.S (u.1,I)

theorem difference_eq (v : V × V) (I : V) (w : E m) :
    2 * difference G H e v I w =
      recentered G H e (v,w) - 2 * G.S ((project q p t a + v).1,I) := by
  unfold difference recentered transverse phase
  dsimp only
  ring

def SamePrimitive : Prop := ∃ F : V × V → ℝ,
  (∀ᶠ r in 𝓝 a, G.S (project q p t r) =
    F r + ⟪r.1,r.2⟫ + t/2 * ⟪p r,p r⟫) ∧
  (∀ᶠ r in 𝓝 a, H.S (project q p s r) =
    F r + ⟪r.1,r.2⟫ + s/2 * ⟪p r,p r⟫)

theorem residual_eq (hs : SamePrimitive G H) :
    ∀ᶠ v in 𝓝 0, ∀ I : V, difference G H e v I 0 = residual G v I := by
  obtain ⟨F,hg,hh⟩ := hs
  have hi : Tendsto (fun v => project q p t a + v) (𝓝 0) (𝓝 (project q p t a)) := by
    simpa [Pi.add_def] using ((continuous_const (y := project q p t a)).add
      (continuous_id (X := V × V))).continuousAt (x := 0) |>.tendsto
  filter_upwards [hi.eventually (center_value G H F hg hh)] with v hv I
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [difference_eq]
  unfold recentered residual
  simp only [map_zero,add_zero]
  rw [← hv I]
  ring

/-- Near zero the exact physical phase is the residual action phase
plus the centered Morse phase in π/h normalization. -/
theorem split_phase {f : (V × V) × E m → ℝ} (he : f =ᶠ[𝓝 0] recentered G H e)
    (hs : SamePrimitive G H) :
    ∀ᶠ x in 𝓝 0, ∀ I : V,
      2 * difference G H e x.1 I x.2 = 2 * residual G x.1 I + (f x - f (x.1,0)) := by
  have hi : Tendsto (fun x : (V × V) × E m => (x.1,(0:E m))) (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk continuous_const).continuousAt.tendsto
  have hj : Tendsto (@Prod.fst (V × V) (E m)) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto
  filter_upwards [he,hi.eventually he,hj.eventually (residual_eq G H e hs)] with x hx hy hz I
  rw [← hz I,difference_eq,difference_eq,hx,hy,Prod.mk.eta]
  ring

end BerryTabor.Canonical.PhaseBridge
