module

public import BerryTabor.TransverseAngular

@[expose] public section


/-! # Finite sums of differently charted critical integrals -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d n : ℕ}

structure AngularOutput (d : ℕ) where
  b : Actions d → ℂ
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b

namespace AngularOutput

def evaluate (B : AngularOutput d) (h : ℝ) (I J : E d) := angularIntegral B.b h I J

def scale (B : AngularOutput d) (c : ℂ) : AngularOutput d :=
  ⟨fun x => c * B.b x,contDiff_const.mul B.smooth,B.compact.mul_left⟩

theorem scale_eval (B : AngularOutput d) (c : ℂ) (h : ℝ) (I J : E d) :
    (B.scale c).evaluate h I J = c * B.evaluate h I J := by
  simp only [scale,evaluate,angularIntegral,mul_assoc,integral_const_mul]

def combine (B : Fin n → AngularOutput d) : AngularOutput d :=
  ⟨fun x => ∑ i, (B i).b x, ContDiff.sum (fun i _ => (B i).smooth),
    by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion (fun i => (B i).compact)) ?_
    intro x hx
    by_contra hn
    exact hx (Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport (fun hi => hn (mem_iUnion.mpr ⟨i,hi⟩)))⟩

theorem integrable (B : AngularOutput d) (h : ℝ) (I J : E d) :
    Integrable (fun x => B.b ((h,I,J),x) * Bilinear.oscillation h ⟪x,J-I⟫) := by
  have hc : Continuous (fun x => B.b ((h,I,J),x) * Bilinear.oscillation h ⟪x,J-I⟫) := by
    have hu := B.smooth.continuous
    unfold Bilinear.oscillation
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (B.compact.image continuous_snd) ?_
  intro x hx
  exact ⟨((h,I,J),x),subset_closure (left_ne_zero_of_mul hx),rfl⟩

theorem combine_eval (B : Fin n → AngularOutput d) (h : ℝ) (I J : E d) :
    (combine B).evaluate h I J = ∑ i, (B i).evaluate h I J := by
  simp only [evaluate,combine,angularIntegral,Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => (B i).integrable h I J

end AngularOutput

/-- All phases and their nonlinear cotangent transition are chosen before
the amplitude. The admissible neighbourhood is produced by angular_exact. -/
structure Overlap (d : ℕ) where
  q : E d × E d → E d
  p : E d × E d → E d
  Q : E d × E d → E d
  P : E d × E d → E d
  a : E d × E d
  t : ℝ
  s : ℝ
  G : Generator q p a t
  H : Generator Q P a s
  F : E d → E d
  change : Change q p Q P a F
  smooth : ContDiff ℝ ∞ G.S
  smooth' : ContDiff ℝ ∞ H.S
  agree : SamePrimitive G H

namespace Overlap
variable (U : Overlap d)

def base : Data d := (0,center U.q U.Q U.P U.s U.a)

def domain : Set (Data d) :=
  (angular_exact U.G U.H U.F U.change U.smooth U.smooth' U.agree).choose

theorem near : U.domain ∈ 𝓝 U.base :=
  (angular_exact U.G U.H U.F U.change U.smooth U.smooth' U.agree).choose_spec.1

def contribution (A : Data d → ℂ) (h : ℝ) (I J : E d) :=
  mixed U.G U.H U.F A h I J / (h:ℂ)^d

theorem integrate (A : Data d → ℂ) (hi : tsupport A ⊆ U.domain) (ha : ContDiff ℝ ∞ A) :
    ∃ B : AngularOutput d, ∃ ρ : ℝ, 0 < ρ ∧ ∃ ζ : Circle,
      B.b ((0,U.a.2,U.a.2),U.a.1) = (ζ:ℂ) * (ρ • A U.base) ∧
      ∀ h : ℝ, 0 < h → ∀ I J, U.contribution A h I J = B.evaluate h I J := by
  obtain ⟨σ,_,ρ,hρ,hh⟩ :=
    (angular_exact U.G U.H U.F U.change U.smooth U.smooth' U.agree).choose_spec.2
  obtain ⟨b,hb,hc,he,hf⟩ := hh A hi ha
  let B : AngularOutput d := ⟨b,hb,hc⟩
  let ζ := Circle.exp (Real.pi/4 * ∑ i, σ i)
  refine ⟨B.scale (ζ:ℂ),ρ,hρ,ζ,?_,fun h hp I J => ?_⟩
  · exact congrArg (fun z => (ζ:ℂ) * z) he
  rw [contribution,hf h hp,B.scale_eval]
  change ((h:ℂ)^d * (ζ:ℂ) * angularIntegral b h I J) / (h:ℂ)^d = (ζ:ℂ) * angularIntegral b h I J
  rw [mul_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne'))]

end Overlap

structure Term (d : ℕ) where
  U : Overlap d
  A : Data d → ℂ
  inside : tsupport A ⊆ U.domain
  smooth : ContDiff ℝ ∞ A

def Term.result (t : Term d) := (t.U.integrate t.A t.inside t.smooth).choose

theorem Term.eval (t : Term d) (h : ℝ) (hh : 0 < h) (I J : E d) :
    t.U.contribution t.A h I J = t.result.evaluate h I J := by
  obtain ⟨_,_,_,_,he⟩ := (t.U.integrate t.A t.inside t.smooth).choose_spec
  exact he h hh I J

end BerryTabor.Canonical.Transport
