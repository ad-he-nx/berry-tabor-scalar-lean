module

public import BerryTabor.MatchingLocalFourierCanonical
public import BerryTabor.MatchingLocalFourierImage

@[expose] public section


/-!
# Exact physical graph of an incoming oscillatory integral operator

The input angles are expanded in the torus Fourier basis. A general
polynomial prefactor allows h-dependent phases and normalizations.
All incoming vectors are mapped into the physical graph domain, and
the true image differs from a synthesized oscillatory integral by a
negligible operator.
-/


noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instOperatorGraphCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instOperatorGraphProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}


open IntegralActions (coord)
open Stationary (E Amp)
open scoped FourierTransform RealInnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {P : ℝ → Y →ₗ.[ℂ] Y} {q : ℝ → Point d → Angle d → ℂ}
    {I U : Vec d →L[ℂ] Y} {f : SquareCut (Angle d)}

open PhaseShift IntegralActions

variable {S : E d × E d → ℝ} {a : Canonical.Input d → ℂ}
    {b : Left.Data d → ℂ} {K : Set (E d)}

def transportColumns (θ : Offset d) (o : Point d) (weight : ℝ → lattice d → ℂ)
    (I : Vec d →L[ℂ] Y) (S : E d × E d → ℝ) (t : ℝ)
    (a : Canonical.Input d → ℂ) : Columns Y d :=
  fun h n => weight h n • I (chartVector o (Canonical.state S t a h (point θ h n)))

theorem chartVector_zero (o : Point d) : chartVector o 0 = 0 := by
  rw [chartVector_eq (v := (0 : C(Angle d,ℂ))) (fun _ => rfl)]
  exact map_zero _

theorem transport_zero (θ : Offset d) (o : Point d) (weight : ℝ → lattice d → ℂ)
    (I : Vec d →L[ℂ] Y) (S : E d × E d → ℝ) (t h : ℝ) (n : lattice d)
    (hz : ∀ x η, a (h,x,η,point θ h n) = 0) :
    transportColumns θ o weight I S t a h n = 0 := by
  have he : Canonical.state S t a h (point θ h n) = 0 := by
    funext x
    simp [Canonical.state,Left.wave,hz]
  rw [transportColumns,he,chartVector_zero,map_zero,smul_zero]

theorem RapidAction.operator (A : RapidAction P q I U f)
    (hclosed : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed)
    (hs : ContDiff ℝ ∞ S) (t : ℝ) (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hK : IsCompact K) (hU : LocalOutput U K)
    (hmatch : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      ∀ ξ, q h (coord d ξ) (torus x) = b (h,x,ξ))
    {o : Point d} (hi : K ⊆ interior (cell o)) (hin : Footprint a ⊆ K)
    (hf : ∀ x ∈ Footprint a, f.val (torus x) = 1)
    (θ : Offset d) {weight : ℝ → lattice d → ℂ}
    (hscale : ∃ (M : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ n : lattice d, ‖weight h n‖ * h^M ≤ D) :
    ∃ c : Canonical.Input d → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      Footprint c ⊆ interior (cell o) ∧ SliceSupported a c ∧
      (∀ x z, c (0,x,z) = b (0,x,Canonical.momentum t (x,z))*a (0,x,z)) ∧
      ∃ L, Polar.Graph P (synth (transportColumns θ o weight I S t a)) L ∧
        Negligible (L - synth (transportColumns θ o weight U S t c)) := by
  obtain ⟨c,hc,hcc,hi',hsl,hc0,he⟩ := A.state hclosed hs t ha hca hb hK hU hmatch hi hin hf
  let V := (fun z : Canonical.Input d => z.2.2.2) '' tsupport a
  have hV : IsCompact V := hca.image (continuous_snd.comp (continuous_snd.comp continuous_snd))
  refine ⟨c,hc,hcc,hi',hsl,hc0,graph_synthesis (θ := θ) hclosed hV ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    intro n hn
    have hz (x η) : a (h,x,η,point θ h n) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hn ⟨_,hm,rfl⟩)
    exact ⟨transport_zero _ _ _ _ _ _ _ _ hz,transport_zero _ _ _ _ _ _ _ _
      (fun x η => hsl _ hh (η,point θ h n) (fun y => hz y η) x)⟩
  intro N
  obtain ⟨M,D,hD,hd⟩ := hscale
  obtain ⟨B,hB,hb⟩ := he (M+N)
  refine ⟨D*B,by positivity,?_⟩
  filter_upwards [hb,hd,self_mem_nhdsWithin] with h hh hd (hp : 0 < h)
  intro n
  obtain ⟨y,hy,hy'⟩ := hh (point θ h n)
  refine ⟨weight h n • y,(P h).graph.smul_mem (weight h n) hy,?_⟩
  rw [transportColumns,← smul_sub,norm_smul]
  refine (mul_le_mul_of_nonneg_left hy' (norm_nonneg _)).trans ?_
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_right (hd n) (show 0 ≤ B*h^N by positivity)]

end BerryTabor.Toroidal.FourierLocal
