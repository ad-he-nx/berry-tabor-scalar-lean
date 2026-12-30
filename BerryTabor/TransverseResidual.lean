module

public import BerryTabor.TransverseShift
public import BerryTabor.PhaseBridgeStationary

@[expose] public section


/-! # Cancellation of the critical value under cotangent changes of coordinates -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p Q P : V × V → V} {s t : ℝ} {a : V × V}
    (G : Generator q p a t) (H : Generator Q P a s)
    (F : V → V)
    {m : ℕ} (e : E m ≃L[ℝ] (V × V))


def SamePrimitive : Prop := ∃ R : V × V → ℝ,
  (∀ᶠ r in 𝓝 a, G.S (project q p t r) =
    R r + ⟪r.1,r.2⟫ + t/2 * ⟪p r,p r⟫) ∧
  (∀ᶠ r in 𝓝 a, H.S (project Q P s r) =
    R r + ⟪r.1,r.2⟫ + s/2 * ⟪P r,P r⟫)

theorem critical_value (hf : Change q p Q P a F) (hp : SamePrimitive G H) :
    ∀ᶠ u in 𝓝 (project q p t a), transverse F H.S s t u (center q Q P s (G.z u)) = G.S u := by
  obtain ⟨R,hg,hh⟩ := hp
  have hc := G.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [G.source.self_of_nhds] at hc
  filter_upwards [G.target,hc.eventually hg,hc.eventually hh,hc.eventually hf.lifted]
    with u hu ht hs hr
  have he := hu.1.2.2.1
  rw [he] at ht
  have hy : u.1 = q (G.z u) + t • p (G.z u) := (congrArg Prod.fst he).symm
  have hj : u.2 = (G.z u).2 := (congrArg Prod.snd he : (project q p t (G.z u)).2 = _).symm
  have hz : ((center q Q P s (G.z u)).2,u.2) = project Q P s (G.z u) := Prod.ext rfl hj
  unfold transverse jointPhase phase
  dsimp only
  rw [hz,hs,ht,hy]
  simp only [center,hr.1,add_sub_cancel_left,real_inner_smul_left,real_inner_smul_right]
  have h₁ := G.pos.ne'
  have h₂ := H.pos.ne'
  field_simp
  ring

def difference (v : V × V) (I : V) (w : E m) : ℝ :=
  let u := project q p t a + v
  let b := center q Q P s (G.z u) + e w
  phase H.S s (F b.1,b.2,u.2) - phase G.S t (b.1,u.1,I)

theorem difference_eq (v : V × V) (I : V) (w : E m) :
    2 * difference G H F e v I w =
      recentered G H F e (v,w) - 2 * G.S ((project q p t a + v).1,I) := by
  unfold difference recentered transverse jointPhase phase
  dsimp only
  ring

open PhaseBridge (residual oscillation oscillation_factor)

theorem residual_eq (hf : Change q p Q P a F) (hs : SamePrimitive G H) :
    ∀ᶠ v in 𝓝 0, ∀ I : V, difference G H F e v I 0 = residual G v I := by
  have hi : Tendsto (fun v => project q p t a + v) (𝓝 0) (𝓝 (project q p t a)) := by
    simpa [Pi.add_def] using ((continuous_const (y := project q p t a)).add
      (continuous_id (X := V × V))).continuousAt (x := 0) |>.tendsto
  filter_upwards [hi.eventually (critical_value G H F hf hs)] with v hv I
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [difference_eq]
  unfold recentered PhaseBridge.residual
  simp only [map_zero,add_zero,hv]
  ring

theorem split_phase {f : (V × V) × E m → ℝ} (he : f =ᶠ[𝓝 0] recentered G H F e)
    (hf : Change q p Q P a F) (hs : SamePrimitive G H) :
    ∀ᶠ x in 𝓝 0, ∀ I : V,
      2 * difference G H F e x.1 I x.2 = 2 * residual G x.1 I + (f x - f (x.1,0)) := by
  have hi : Tendsto (fun x : (V × V) × E m => (x.1,(0:E m))) (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk continuous_const).continuousAt.tendsto
  have hj : Tendsto (@Prod.fst (V × V) (E m)) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto
  filter_upwards [he,hi.eventually he,hj.eventually (residual_eq G H F e hf hs)] with x hx hy hz I
  rw [← hz I,difference_eq,difference_eq,hx,hy,Prod.mk.eta]
  ring

def integral (A : E m → ℂ) (v : V × V) (I : V) (h : ℝ) :=
  ∫ w, A w * oscillation h (difference G H F e v I w)

def good (f : (V × V) × E m → ℝ) : Set ((V × V) × E m) :=
  {x | ∀ I : V, 2 * difference G H F e x.1 I x.2 =
    2 * residual G x.1 I + (f x - f (x.1,0))}

theorem extract {A : E m → ℂ} {f : (V × V) × E m → ℝ}
    (v : V × V)
    (hs : ∀ w ∈ Function.support A, (v,w) ∈ good G H F e f) (I : V) (h : ℝ) :
    integral G H F e A v I h / oscillation h (residual G v I) =
      Morse.wave (Morse.slice f v) A h := by
  apply (div_eq_iff (Complex.exp_ne_zero _)).mpr
  rw [integral,Morse.wave,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with w
  change A w * _ = A w * _ * _
  by_cases hw : A w = 0
  · rw [hw,zero_mul,zero_mul,zero_mul]
  have he := hs w hw I
  rw [oscillation_factor he]
  simp only [Morse.slice,PhaseBridge.oscillation]
  ring

end BerryTabor.Canonical.Transport
