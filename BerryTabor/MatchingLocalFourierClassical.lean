module

public import BerryTabor.MatchingLocalFourierAngular
public import BerryTabor.MatchingLocalFourierGradient
public import BerryTabor.MatchingLocalFourierModel

@[expose] public section


/-!
# Local classical symbols in ordinary coordinates

We use h-dependent left quantization on a fixed configuration atlas.
The expansion need only be supplied to first order for the Weyl count.
All angular sums include the full frequency lattice. The lower-order
part may be complex and need not be differentiable in h.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff Classical

local instance instClassicalCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instClassicalProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

def asAngular (f : Angle d → Point d → ℝ) (ξ : Point d) (t : Angle d) :=
  (f t ξ:ℂ)

/-- Derivative estimates on a smooth extension of the principal symbol
off the support of one chart cutoff. -/
structure Classical (d : ℕ) where
  val : Angle d → Point d → ℝ
  weight : Point d → ℝ
  temperate : Temperate weight
  elliptic : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ t ξ, weight ξ ≤ C * (val t ξ + c)
  proper : ∀ t R, Bornology.IsBounded (val t ⁻¹' Iic R)
  gradient : ∀ t, Gradient weight (val t)
  weight_gradient : Gradient weight weight
  angular : ∃ D : ℝ, 0 ≤ D ∧ AngularBounds weight D (asAngular val)

namespace Classical

variable (A : Classical d)

def principal : Principal d where
  val := A.val
  continuous t := (A.gradient t).1.continuous
  proper := A.proper
  weight := A.weight
  pos := A.temperate.pos
  elliptic := A.elliptic
  shift t := (A.gradient t).shift A.temperate
  weight_shift := A.weight_gradient.shift A.temperate
  mode := AngularBounds.mode (asAngular A.val)
  major := envelope A.angular.choose
  nonneg := envelope_nonneg A.angular.choose_spec.1
  summable := envelope_summable _
  control := A.angular.choose_spec.2.estimate A.angular.choose_spec.1 A.temperate.pos
  series := A.angular.choose_spec.2.synthesis A.angular.choose_spec.1 A.temperate.pos

def Entries (a : Point d → Angle d → ℂ) (h : ℝ) (u v : Vec d) :=
  ∀ n : Label d, HasSum (fun k : Label d =>
    mFourierCoeff (a (latticePoint h (n-k))) k * coeff u (n-k)) (coeff v n)

theorem entries_bound {D h : ℝ} (hD : 0 ≤ D)
    {r : Point d → Angle d → ℂ} (hr : AngularBounds A.weight D r)
    {u w : Vec d} (hw : Diagonal A.weight h u w) :
    ∃ z, Entries r h u z ∧ ‖z‖ ≤ (∑' k : Label d, envelope D k) * ‖w‖ := by
  choose v hv hn using fun k => relative_diagonal
    (p := A.weight ∘ latticePoint h) (a := AngularBounds.mode r k ∘ latticePoint h)
    (fun n => A.temperate.pos _) (envelope_nonneg hD k)
    (fun n => hr.estimate hD A.temperate.pos _ _) hw
  have he (k) : ‖modulate k (v k)‖ ≤ envelope D k * ‖w‖ := by
    rw [modulate_norm]
    exact hn k
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he
    ((envelope_summable D).mul_right ‖w‖)
  refine ⟨_,fun n => ?_,(norm_tsum_le_tsum_norm hs).trans ?_⟩
  · have hu := coeff_sum hs.of_norm.hasSum n
    simp only [modulate_coeff,hv,Function.comp_apply] at hu
    exact hu
  rw [← tsum_mul_right]
  exact hs.tsum_le_tsum he ((envelope_summable D).mul_right _)

def total (r : Point d → Angle d → ℂ) (h : ℝ) (ξ : Point d) (t : Angle d) :=
  (A.val t ξ:ℂ) + (h:ℂ) * r ξ t

theorem mode_total {D : ℝ} {r : Point d → Angle d → ℂ} (hr : AngularBounds A.weight D r)
    (h : ℝ) (ξ : Point d) (k : Label d) :
    mFourierCoeff (A.total r h ξ) k =
      A.principal.mode k ξ + (h:ℂ) * mFourierCoeff (r ξ) k := by
  change _ = mFourierCoeff (asAngular A.val ξ) k + _
  have hf := A.angular.choose_spec.2.continuous ξ
  have hg := hr.continuous ξ
  unfold mFourierCoeff total
  simp only [smul_eq_mul,mul_add,mul_left_comm _ (h:ℂ)]
  rw [integral_add,integral_const_mul]
  · rfl
  · exact ((mFourier (-k)).continuous.mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul ((mFourier (-k)).continuous.mul hg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem equation {D E h g : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hh : 0 < h) (hg : 0 ≤ g)
    {r : Point d → Angle d → ℂ} (hr : AngularBounds A.weight D r)
    {u w v y : Vec d} (hw : Diagonal A.weight h u w)
    (hy : Entries (A.total r h) h u y) (he : ‖y-v‖ ≤ h*E*g) :
    A.principal.Equation h u v ((∑' k : Label d, envelope D k) + E) g := by
  obtain ⟨z,hz,hb⟩ := A.entries_bound hD hr hw
  refine ⟨w,y-(h:ℂ) • z,hw,fun n => ?_,?_⟩
  · have hs := (hy n).sub ((hz n).mul_left (h:ℂ))
    simp only [A.mode_total hr,add_mul,mul_assoc,add_sub_cancel_right] at hs
    simp only [coeff,inner_sub_right,inner_smul_right] at hs ⊢
    exact hs
  rw [sub_right_comm]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_of_nonneg hh.le]
  refine (add_le_add he (mul_le_mul_of_nonneg_left hb hh.le)).trans ?_
  have hn : 0 ≤ ∑' k : Label d, envelope D k := tsum_nonneg (envelope_nonneg hD)
  linarith only [mul_nonneg (mul_nonneg hh.le hn) hg,
    mul_nonneg (mul_nonneg hh.le hE) (norm_nonneg w)]

end Classical

variable {M X : Type} [MeasurableSpace M] [MeasurableSpace X] {m : Measure M}
    {π : X → M} {μ : Measure X} {J : Type} [Fintype J] {C : BasePartition m J d}

/-- A fixed classical configuration atlas. The last estimate allows
a first-order commutator with the partition cutoff and remote smooth
errors, and is stated on the physical operator domain. -/
structure ClassicalSystem (A : Atlas C π μ) (H : X → ℝ)
    (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) where
  coordinates : C.Coordinates
  symbol : J → Classical d
  same : ∀ i t, t ∈ (C.chart i).domain → (C.chart i).localCut.val t ≠ 0 →
    ∀ ξ, H ((A.chart i).phase (t,ξ)) = (symbol i).val t ξ
  lower : J → ℝ → Point d → Angle d → ℂ
  controlled : ∀ i, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    AngularBounds (symbol i).weight D (lower i h)
  local_eq : ∀ i, ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v : (P h).domain,
    let u := C.frame.channel i (v : Lp ℂ 2 m)
    ∃ w y, Diagonal (symbol i).weight h u w ∧
      Classical.Entries ((symbol i).total (lower i h) h) h u y ∧
      ‖y - C.frame.channel i (P h v)‖ ≤ h * E * (‖(v:Lp ℂ 2 m)‖ + ‖P h v‖)

namespace ClassicalSystem

variable {A : Atlas C π μ} {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    (S : ClassicalSystem A H P)

def system : FourierSystem A H P where
  coordinates := S.coordinates
  symbol i := (S.symbol i).principal
  same := S.same
  local_eq i := by
    obtain ⟨D,hD,hd⟩ := S.controlled i
    obtain ⟨E,hE,he⟩ := S.local_eq i
    refine ⟨(∑' k : Label d, envelope D k) + E,?_⟩
    filter_upwards [hd,he,self_mem_nhdsWithin] with h hr hh (hp : 0 < h)
    intro v
    obtain ⟨w,y,hw,hy,hv⟩ := hh v
    exact (S.symbol i).equation hD hE hp (by positivity) hr hw hy hv

include S in
theorem localFourier (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) :
    LocalFourier μ H P d := S.system.localFourier hs

end ClassicalSystem
end BerryTabor.Toroidal.FourierLocal
