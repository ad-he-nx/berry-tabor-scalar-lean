module

public import BerryTabor.TransportColumn
public import BerryTabor.TransportPulled

@[expose] public section


/-!
# Stationarity in an actual product of two packets

The two auxiliary critical equations and the equality of momenta are
deduced from stationarity in the three integration variables.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Integral
open Set Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {φ ψ : Integration d → ℝ} {a b : Input d → ℂ}
    {s t : ℝ} {u : Arena d}

theorem product_supported (hu : u ∈ tsupport (product a b t s)) :
    (u.1.1,u.2.2.1,u.2.1,u.1.2.1) ∈ tsupport a ∧
    (u.1.1,u.2.2.1,u.2.2.2,u.1.2.2) ∈ tsupport b := by
  let L (w : Arena d) := (w.1.1,w.2.2.1,w.2.1,w.1.2.1)
  let R (w : Arena d) := (w.1.1,w.2.2.1,w.2.2.2,w.1.2.2)
  have hc : IsClosed (L ⁻¹' tsupport a ∩ R ⁻¹' tsupport b) :=
    ((isClosed_tsupport _).preimage (show Continuous L by unfold L; fun_prop)).inter
      ((isClosed_tsupport _).preimage (show Continuous R by unfold R; fun_prop))
  refine closure_minimal ?_ hc hu
  intro w hw
  have hh := right_ne_zero_of_mul (show product a b t s w ≠ 0 from hw)
  refine ⟨subset_closure ?_,subset_closure (right_ne_zero_of_mul hh)⟩
  intro h
  change a (w.1.1,w.2.2.1,w.2.1,w.1.2.1) = 0 at h
  exact left_ne_zero_of_mul hh (by rw [h,map_zero])

theorem stationary_eq (hf : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ ψ)
    (hu : stationary (delta φ ψ) u) (x y z : E d) :
    fderiv ℝ φ (u.2.2.1,u.2.1,u.1.2.1) (x,y,0) =
    fderiv ℝ ψ (u.2.2.1,u.2.2.2,u.1.2.2) (x,z,0) := by
  let L (v : Integration d) := (v.2.1,v.1,u.1.2.1)
  let R (v : Integration d) := (v.2.1,v.2.2,u.1.2.2)
  have ha := hasFDerivAt_fst (𝕜 := ℝ) (p := u.2)
  have hb := hasFDerivAt_snd (𝕜 := ℝ) (p := u.2)
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := u.2.2)).comp u.2 hb
  have hz := (hasFDerivAt_snd (𝕜 := ℝ) (p := u.2.2)).comp u.2 hb
  have hL := HasFDerivAt.comp (f := L) u.2 ((hf.differentiable (by simp)) _).hasFDerivAt
    (hx.prodMk (ha.prodMk (hasFDerivAt_const u.1.2.1 u.2)))
  have hR := HasFDerivAt.comp (f := R) u.2 ((hg.differentiable (by simp)) _).hasFDerivAt
    (hx.prodMk (hz.prodMk (hasFDerivAt_const u.1.2.2 u.2)))
  have he := (hR.const_mul (2*Real.pi)).sub (hL.const_mul (2*Real.pi))
  have hh := hu.2
  rw [show fderiv ℝ (slice (delta φ ψ) u.1) u.2 = _ from he.fderiv] at hh
  have hv := DFunLike.congr_fun hh (y,x,z)
  change 2*Real.pi * fderiv ℝ ψ (R u.2) (x,z,0) -
    2*Real.pi * fderiv ℝ φ (L u.2) (x,y,0) = 0 at hv
  exact mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) (sub_eq_zero.mp hv).symm

theorem auxiliary_left (hf : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ ψ)
    (hu : stationary (delta φ ψ) u) (v : E d) :
    fderiv ℝ φ (u.2.2.1,u.2.1,u.1.2.1) (0,v,0) = 0 :=
  (stationary_eq hf hg hu 0 v 0).trans (map_zero _)

theorem auxiliary_right (hf : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ ψ)
    (hu : stationary (delta φ ψ) u) (v : E d) :
    fderiv ℝ ψ (u.2.2.1,u.2.2.2,u.1.2.2) (0,v,0) = 0 :=
  (stationary_eq hf hg hu 0 0 v).symm.trans (map_zero _)

end BerryTabor.Canonical.Transport.Integral
