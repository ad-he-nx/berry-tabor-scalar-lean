module

public import BerryTabor.DivisionSynthesis
public import BerryTabor.DivisionLinear

@[expose] public section


/-! # Lifting an angular factor through the original sheared column -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology MeasureTheory IntegralActions Symbol Toroidal Stationary
open PhaseShift
open Bilinear (split)
open scoped ContDiff

variable {d : ℕ} {S : E d × E d → ℝ} {a : Input d → ℂ}
    {D : Set (Space d)} {ψ : Space d → ℂ}
    {t : ℝ} {q p : E d × E d → E d} {z : E d × E d → E d × E d}

def unwrap (d : ℕ) : Arg (E (d+d)) d ≃L[ℝ] Input d :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (unpack (split d))

def lift (S : E d × E d → ℝ) (t : ℝ) (a : Input d → ℂ)
    (b : Polar.Factor D) (ψ : Space d → ℂ) : Input d → ℂ :=
  cutShift (columnPhase (split d) S t) (Observation.put a) b ψ ∘ (unwrap d).symm

def slideBack (w : Input d × Space d) : Input d :=
  (w.1.1,w.1.2.1,w.1.2.2.1,w.1.2.2.2 - w.2)

theorem lift_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (b : Polar.Factor D) (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) : ContDiff ℝ ∞ (lift S t a b ψ) :=
  (cutShift_smooth (columnPhase_smooth (split d) hs t) (Observation.put_smooth ha)
    (Observation.put_compact hc) b hψ hk).comp (unwrap d).symm.contDiff

theorem lift_compact (S : E d × E d → ℝ) (t : ℝ) (hc : HasCompactSupport a)
    (b : Polar.Factor D) (hk : HasCompactSupport ψ) :
    HasCompactSupport (lift S t a b ψ) :=
  (cutShift_compact (columnPhase (split d) S t) (Observation.put_compact hc) b hk).comp_homeomorph
    (unwrap d).symm.toHomeomorph

theorem lift_support (S : E d × E d → ℝ) (t : ℝ) (hc : HasCompactSupport a)
    (b : Polar.Factor D) (hk : HasCompactSupport ψ) :
    tsupport (lift S t a b ψ) ⊆ slideBack '' (tsupport a ×ˢ tsupport ψ) := by
  apply closure_minimal _ ((hc.prod hk).image (show Continuous slideBack by
    unfold slideBack; fun_prop)).isClosed
  intro u hu
  obtain ⟨⟨v,k⟩,⟨hv,hk⟩,he⟩ := cutShift_support (columnPhase (split d) S t)
    (Observation.put_compact hc) b hk (subset_closure (show cutShift (columnPhase (split d) S t)
      (Observation.put a) b ψ ((unwrap d).symm u) ≠ 0 from hu))
  have hs : tsupport (Observation.put a) ⊆ unwrap d ⁻¹' tsupport a :=
    closure_minimal (fun p h => subset_closure h) ((isClosed_tsupport _).preimage (unwrap d).continuous)
  exact ⟨(unwrap d v,k),⟨hs hv,hk⟩,(congrArg (unwrap d) he).trans
    ((unwrap d).apply_symm_apply u)⟩

theorem lift_zero (hs : ContDiff ℝ ∞ S) (a : Input d → ℂ) (b : Polar.Factor D)
    (hψ : ψ 0 = 1) (x y I : E d) (hg : GeneratedAt q p t z S (y,I)) :
    lift S t a b ψ (0,x,y,I) =
      a (0,x,y,I) * b.f I (Angular.project (coord d (z (y,I)).1)) := by
  let w := (split d).symm (x,y)
  have he : (split d) w = (x,y) := (split d).apply_symm_apply _
  have hg' : GeneratedAt q p t z S (((split d) w).2,I) := by rw [he]; exact hg
  change cutShift _ _ _ _ (0,w,I) = _
  rw [cutShift_zero _ _ _ hψ,canonical_shift (split d) hs _ b w I hg']
  change a (0,((split d) w).1,((split d) w).2,I) * _ = _
  rw [he]

end BerryTabor.Canonical.Division
