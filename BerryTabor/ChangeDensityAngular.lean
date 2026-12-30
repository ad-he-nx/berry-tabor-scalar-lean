module

public import BerryTabor.ChangeDensityPhysical
public import BerryTabor.ChangeDensitySupport

@[expose] public section


/-!
# Exact angular transform with its full principal coefficient

Both the phase and the modulus are determined geometrically. The trace
formula holds on a neighbourhood of the common point, with zero trace
outside that neighbourhood. All choices of neighbourhood and density
are made before choosing a cutoff or amplitude.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff
open PhaseBridge (jac)
variable {d : ℕ} {q p Q P : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator Q P a s) (F : E d → E d)

def diagonalData (q p Q P : E d × E d → E d) (s t : ℝ) (a x : E d × E d) : Data d :=
  (diagIndex (project q p t a) (project q p t x), center q Q P s x)

def leadingMagnitude (q p Q P : E d × E d → E d) (F : E d → E d) (s t : ℝ)
    (x : E d × E d) (m : ℝ) : Prop :=
  0 < m ∧ m^2 * |(fderiv ℝ F (q x)).det| =
    (s*t)^d * |(jac q p t x).det| * |(jac Q P s x).det|

def signatureFactor (q p Q P : E d × E d → E d) (s t : ℝ) (a : E d × E d) : Circle :=
  Circle.exp (Real.pi/4 *
    (Inertia.projectionIndex q p t a - Inertia.projectionIndex Q P s a))

theorem magnitude_mul {x : E d × E d} {m : ℝ}
    (hJ : 0 < |(jac q p t x).det|) (hm : 0 < m)
    (hr : Ratio q p Q P F s t x m) :
    leadingMagnitude q p Q P F s t x (|(jac q p t x).det| * m) := by
  refine ⟨mul_pos hJ hm,?_⟩
  unfold Ratio at hr
  calc
    _ = m^2 * (|(fderiv ℝ F (q x)).det| * |(jac q p t x).det|) *
      |(jac q p t x).det| := by ring
    _ = _ := by rw [hr]; ring

theorem angular_exact_density (hf : Change q p Q P a F) (hg : ContDiff ℝ ∞ G.S)
    (hs : ContDiff ℝ ∞ H.S) (ha : SamePrimitive G H) :
    ∃ B ∈ 𝓝 ((0 : Variables d),center q Q P s a),
    ∃ X ∈ 𝓝 a, ∃ m : E d × E d → ℝ,
      (∀ x ∈ X, G.z (project q p t x) = x ∧ leadingMagnitude q p Q P F s t x (m x)) ∧
    ∀ A : Data d → ℂ, tsupport A ⊆ B → ContDiff ℝ ∞ A →
    ∃ b : Actions d → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ x ∈ X, b (diagPoint x) = m x • A (diagonalData q p Q P s t a x)) ∧
      (∀ x ∉ X, b (diagPoint x) = 0) ∧
      ∀ h : ℝ, 0 < h → ∀ I J, mixed G H F A h I J =
        (h:ℂ)^d * (signatureFactor q p Q P s t a : ℂ) * angularIntegral b h I J := by
  let y := project q p t a
  obtain ⟨c,hc⟩ := angle_chart hg G.target
  obtain ⟨D,hD,σ,hσ,hsig,ρ,W,hW,hρ,hE⟩ :=
    exact_physical_density G H F hf hs ha (clock d) (inputSet_near G c hc)
  let m (x : E d × E d) := |(jac q p t x).det| * ρ (diagIndex y (project q p t x))
  refine ⟨D,hD,outputSet G c W,outputSet_near G c hc hW,m,?_,?_⟩
  · intro x hx
    have hJ := hx.1.2.2.2
    rw [hx.2.1] at hJ
    obtain ⟨hp,_,hh⟩ := hρ _ hx.2.2
    rw [show project q p t a + (diagIndex (project q p t a) (project q p t x)).1 =
      project q p t x from first_diag _ _,hx.2.1] at hh
    exact ⟨hx.2.1,magnitude_mul F hJ hp hh⟩
  intro A hsub hA
  obtain ⟨b,hb,hb',hi,h0,herr⟩ := hE A hsub hA
  obtain ⟨hb₁,hb₂,he⟩ := pushed_angle G c hb hb' hi hg
  refine ⟨pushed G c b,hb₁,hb₂,?_,pushed_support G c hi,fun h hh I J => ?_⟩
  · intro x hx
    have hh := h0 _ hx.2.2 rfl
    unfold point at hh
    rw [show project q p t a + (diagIndex (project q p t a) (project q p t x)).1 =
      project q p t x from first_diag _ _,hx.2.1] at hh
    rw [pushed_diag G c b hx,hh,smul_smul]
    rfl
  rw [← he,signatureFactor,← hsig,← Maslov.fresnel σ hσ hh,mixed_eq,
    pairedIntegral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  let u := index y (h,η,I,J)
  have he' := herr u I (show 0 < clock d u from hh)
  have hi' : project q p t a + u.1 = (η,J) := add_sub_cancel _ _
  rw [PhaseBridge.residual,hi'] at he'
  exact he'

end BerryTabor.Canonical.Transport
