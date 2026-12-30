module

public import BerryTabor.UnityConnection

@[expose] public section


/-! # The common angular graph gives stationary points of the exact product. -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
open Transport.Integral
open scoped RealInnerProductSpace

variable {L R : Site c S}

theorem stationary_of {φ ψ : Integration d → ℝ} {u : Arena d}
    (hf : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ ψ) (ht : u.1.1 = 0)
    (hu : ∀ x y z : E d, fderiv ℝ φ (u.2.2.1,u.2.1,u.1.2.1) (x,y,0) =
      fderiv ℝ ψ (u.2.2.1,u.2.2.2,u.1.2.2) (x,z,0)) : stationary (delta φ ψ) u := by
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
  refine ⟨ht,?_⟩
  rw [show fderiv ℝ (slice (delta φ ψ) u.1) u.2 = _ from he.fderiv]
  apply ContinuousLinearMap.ext
  rintro ⟨y,x,z⟩
  change 2*Real.pi * fderiv ℝ ψ (R u.2) (x,z,0) -
    2*Real.pi * fderiv ℝ φ (L u.2) (x,y,0) = 0
  exact sub_eq_zero.mpr (congrArg (2*Real.pi * ·) (hu x y z).symm)

namespace Connection
variable (T : Connection L R)

theorem critical {x : E d × E d} (hx : L.both R x) : stationary T.φ (L.point R x) := by
  obtain ⟨hl,k,hr⟩ := hx
  obtain ⟨hul,hel⟩ := L.inverse hl
  obtain ⟨hur,her⟩ := R.right_inverse hr
  have hf := (T.change x ⟨hl,k,hr⟩).lifted.self_of_nhds
  have hq : T.F (L.q x) = R.q (R.G.z (R.proj x)) := by
    rw [her,(R.periodic hr).1]
    exact hf.1
  have hu : ContDiff ℝ ∞ (phase L.G.S L.t) := moved_smooth (f := id) contDiff_id L.G.smooth L.t
  refine stationary_of hu (moved_smooth T.smooth R.G.smooth R.t) rfl ?_
  intro u v w
  have he := (L.G.good _ hul).graph L.G.pos.ne' (u,v,0)
  rw [hel] at he
  change fderiv ℝ (phase L.G.S L.t) (L.q x,L.proj x) (u,v,0) =
    fderiv ℝ (moved T.F R.G.S R.t) (L.q x,R.proj x) (u,w,0)
  rw [he,moved_differential T.smooth (R.G.good _ hur),hq,
    (R.G.good _ hur).graph R.G.pos.ne',her]
  have hp : C.p R.chart.i (x + (latticeMap d k,0)) = C.p R.chart.i x := (R.periodic hr).2
  rw [hp]
  simp only [inner_zero_right,add_zero]
  exact (hf.2 u).symm

end Connection
end BerryTabor.Canonical.Unity
