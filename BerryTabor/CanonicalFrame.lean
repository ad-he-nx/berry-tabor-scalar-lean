module

public import BerryTabor.CanonicalShear
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section


/-! # The mixed projection of a symplectic frame is an isomorphism -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


def Symplectic (A B : V × V →L[ℝ] V) :=
  ∀ v w, ⟪A v,B w⟫ - ⟪B v,A w⟫ =
    ⟪v.1,w.2⟫ - ⟪v.2,w.1⟫

variable {A B : V × V →L[ℝ] V}

theorem Symplectic.immersion (h : Symplectic A B) (v : V)
    (ha : A (v,0) = 0) (hb : B (v,0) = 0) : v = 0 := by
  have he := h (v,0) (0,v)
  simpa [ha,hb,eq_comm] using he

def mixed (A B : V × V →L[ℝ] V) (t : ℝ) :=
  (A + t • B).prod (ContinuousLinearMap.snd ℝ V V)

theorem mixed_apply (t : ℝ) (v : V × V) :
    mixed A B t v = (A v + t • B v,v.2) := rfl

theorem Symplectic.regular [FiniteDimensional ℝ V] (h : Symplectic A B) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ T : (V × V) ≃L[ℝ] (V × V), T.toContinuousLinearMap = mixed A B t := by
  let i := ContinuousLinearMap.inl ℝ V V
  have hs : ∀ v w, ⟪A (v,0),B (w,0)⟫ = ⟪B (v,0),A (w,0)⟫ := by
    intro v w
    exact sub_eq_zero.mp (by simpa using h (v,0) (w,0))
  filter_upwards [shear (A.comp i) (B.comp i) h.immersion hs] with t ht
  let M := (mixed A B t).toLinearMap
  have hi : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,w⟩ hw
    have hz : w = 0 := congrArg Prod.snd hw
    subst w
    exact Prod.ext (ht v (congrArg Prod.fst hw)) rfl
  have hb : Function.Bijective M := ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective M hb).toContinuousLinearEquiv,rfl⟩

end BerryTabor.Canonical
