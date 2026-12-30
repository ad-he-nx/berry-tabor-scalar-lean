module

public import BerryTabor.MatchingLocalFourierUniform
public import BerryTabor.CanonicalEmission

@[expose] public section


/-!
# Canonical transport through an unbounded local operator

Evaluating the packet theorem at Lebesgue measure times a point mass
gives the physical action on the sheared canonical state uniformly for
every incoming action. Neither the outgoing amplitude nor the remainder
constants depend on this action.
-/


noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instCanonicalTransportCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instCanonicalTransportProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}


open IntegralActions (coord)
open Stationary (E Amp)
open scoped FourierTransform RealInnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {P : ℝ → Y →ₗ.[ℂ] Y} {q : ℝ → Point d → Angle d → ℂ}
    {I U : Vec d →L[ℂ] Y} {f : SquareCut (Angle d)}

variable {S : E d × E d → ℝ} {a : Canonical.Input d → ℂ}
    {b : Left.Data d → ℂ} {K : Set (E d)}

theorem state_family (d : ℕ) :
    Family (fun J : E d => (volume : Measure (E d)).prod (Measure.dirac J)) := by
  intro T hT
  let V := Prod.fst '' T
  have hv : IsCompact V := hT.image continuous_fst
  refine ⟨volume.real V,measureReal_nonneg,fun i => ?_⟩
  change ((volume : Measure (E d)).prod (Measure.dirac i)).real T ≤ volume.real V
  rw [Measure.prod_dirac,measureReal_def,Measure.map_apply (by fun_prop) hT.measurableSet]
  exact measureReal_mono (fun x hx => ⟨(x,i),hx,rfl⟩) hv.measure_lt_top.ne

theorem phase_momentum (hs : ContDiff ℝ ∞ S) (t : ℝ) (x : E d) (y : E d × E d)
    (v : E d) :
    fderiv ℝ (Canonical.phase S t) (x,y) (v,0) = ⟪Canonical.momentum t (x,y),v⟫ := by
  have hu := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y))).fst.sub hasFDerivAt_fst
  have hd := ((hs.differentiable (by simp)) y).hasFDerivAt
  have hg := HasFDerivAt.comp (f := Prod.snd) (x,y) hd
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y)))
  have hh := hg.sub ((hu.inner ℝ hu).const_mul ((2*t)⁻¹))
  rw [show fderiv ℝ (Canonical.phase S t) (x,y) = _ from hh.fderiv]
  change fderiv ℝ S y 0 - (2*t)⁻¹ * (⟪y.1-x,0-v⟫ + ⟪0-v,y.1-x⟫) = _
  rw [real_inner_comm (y.1-x) (0-v)]
  simp only [map_zero,zero_sub,inner_neg_right,Canonical.momentum,real_inner_smul_left,mul_inv_rev]
  ring

theorem RapidAction.state (A : RapidAction P q I U f)
    (hclosed : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed)
    (hs : ContDiff ℝ ∞ S) (t : ℝ) (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hK : IsCompact K) (hU : LocalOutput U K)
    (hmatch : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      ∀ ξ, q h (coord d ξ) (torus x) = b (h,x,ξ))
    {o : Point d} (hi : K ⊆ interior (cell o)) (hin : Footprint a ⊆ K)
    (hf : ∀ x ∈ Footprint a, f.val (torus x) = 1) :
    ∃ c : Canonical.Input d → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      Footprint c ⊆ interior (cell o) ∧ SliceSupported a c ∧
      (∀ x z, c (0,x,z) = b (0,x,Canonical.momentum t (x,z))*a (0,x,z)) ∧
      ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ J, ∃ y : Y,
        (I (chartVector o (Canonical.state S t a h J)), y) ∈ (P h).graph ∧
          ‖y - U (chartVector o (Canonical.state S t c h J))‖ ≤ B*h^N := by
  obtain ⟨c,hc,hcc,hi',hsl,hc0,he⟩ := A.uniform (state_family d) hclosed
    (Canonical.smooth_phase hs t) ha hca hb hK hU hmatch hi hin hf
  refine ⟨c,hc,hcc,hi',hsl,fun x z => hc0 x z _ (phase_momentum hs t x z),fun N => ?_⟩
  obtain ⟨B,hB,hb⟩ := he N
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with h hh
  intro J
  rw [funext (Canonical.state_eq hs ha t h J),funext (Canonical.state_eq hs hc t h J)]
  exact hh J

end BerryTabor.Toroidal.FourierLocal
