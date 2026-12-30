module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! # Affineness from canonical torus transitions

The only part of the symplectic equation used here pairs an action
direction with an angular direction. No derivative of the angular
component in the action direction is needed. Integer winding is required
only along the d fundamental segments based at the angular origin.
-/
noncomputable section
namespace BerryTabor.TorusTransition
open Set Filter Topology Metric
open scoped RealInnerProductSpace

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def axis (i : Fin d) : V d := EuclideanSpace.single i 1

def Mixed (L : V d →L[ℝ] V d) (g : V d → V d) :=
  Differentiable ℝ g ∧ ∀ t u v, ⟪L u, fderiv ℝ g t v⟫ = ⟪u,v⟫

variable {L : V d →L[ℝ] V d} {g : V d → V d}

theorem Mixed.pair (h : Mixed L g) (u v : V d) :
    ⟪L u, g v - g 0⟫ = ⟪u,v⟫ := by
  let a := fun x => ⟪L u, g x - g 0⟫
  let b := fun x => ⟪u,id x⟫
  have ha (x) := (hasFDerivAt_const (𝕜 := ℝ) (L u) x).inner ℝ
    ((h.1 x).hasFDerivAt.sub_const (g 0))
  have hb (x : V d) := (hasFDerivAt_const (𝕜 := ℝ) u x).inner ℝ (hasFDerivAt_id x)
  have he : a = b := by
    refine eq_of_fderiv_eq (𝕜 := ℝ) (fun x => (ha x).differentiableAt)
      (fun x => (hb x).differentiableAt) ?_ 0 (by simp [a,b])
    intro x
    unfold a b
    rw [(ha x).fderiv,(hb x).fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp [h.2]
  exact congrFun he v

theorem Mixed.bijective (h : Mixed L g) : Function.Bijective L := by
  have hi : Function.Injective L := by
    intro a b hab
    have hh := h.pair a (a-b)
    rw [hab,h.pair] at hh
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪a-b,a-b⟫ = 0 by rw [inner_sub_left,hh,sub_self]))
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi⟩

theorem Mixed.unique {M : V d →L[ℝ] V d} {k : V d → V d} (h : Mixed L g)
    (h' : Mixed M k) (hc : ∀ i, g (axis i) - g 0 = k (axis i) - k 0) : L = M := by
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v,hv⟩ := h'.bijective.2 (L u)
  have he : u = v := by
    apply PiLp.ext
    intro i
    have hw := h.pair u (axis i)
    rw [hc i,← hv,h'.pair] at hw
    simpa [axis,EuclideanSpace.inner_single_right] using hw.symm
  exact hv.symm.trans (congrArg M he.symm)

theorem discrete {f : V d → ℝ} {a : V d} (hc : ContinuousAt f a)
    (hi : ∀ᶠ x in 𝓝 a, ∃ z : ℤ, f x = z) : ∀ᶠ x in 𝓝 a, f x = f a := by
  obtain ⟨n,hn⟩ := hi.self_of_nhds
  filter_upwards [hi,hc.eventually (ball_mem_nhds _ (zero_lt_one : (0:ℝ) < 1))]
    with x hx h
  obtain ⟨m,hm⟩ := hx
  rw [Real.dist_eq,hm,hn] at h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have hl : -1 < m-n := by exact_mod_cast h₁
  have hr : m-n < 1 := by exact_mod_cast h₂
  rw [hm,hn,show m = n by omega]

/-- Lifted angular maps, the mixed part of the canonical equations,
    and equality of the angular endpoints modulo the period lattice. -/
structure Lift (a : V d) (f : V d → V d) where
  angle : V d → V d → V d
  base : ∀ t, ContinuousAt (fun x => angle x t) a
  action : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x
  canonical : ∀ᶠ x in 𝓝 a, Mixed (fderiv ℝ f x) (angle x)
  winding : ∀ᶠ x in 𝓝 a, ∀ i j, ∃ z : ℤ, (angle x (axis i) - angle x 0) j = z

variable {a : V d} {f : V d → V d} (U : Lift a f)
include U

theorem Lift.constant_derivative : ∀ᶠ x in 𝓝 a, fderiv ℝ f x = fderiv ℝ f a := by
  have hd (i j : Fin d) : ∀ᶠ x in 𝓝 a,
      (U.angle x (axis i) - U.angle x 0) j = (U.angle a (axis i) - U.angle a 0) j := by
    apply discrete (f := fun x => (U.angle x (axis i) - U.angle x 0) j)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).continuousAt.comp
        ((U.base (axis i)).sub (U.base 0))
    exact U.winding.mono fun _ hx => hx i j
  filter_upwards [U.canonical,eventually_all.mpr fun i => eventually_all.mpr (hd i)] with x hx hv
  exact hx.unique U.canonical.self_of_nhds (fun i => PiLp.ext (hv i))

theorem Lift.affine : ∃ (L : V d ≃L[ℝ] V d) (v : V d), ∀ᶠ x in 𝓝 a, f x = L x + v := by
  let D := fderiv ℝ f a
  let L : V d ≃L[ℝ] V d :=
    (LinearEquiv.ofBijective D.toLinearMap U.canonical.self_of_nhds.bijective).toContinuousLinearEquiv
  obtain ⟨r,hr,h⟩ := eventually_nhds_iff_ball.mp (U.action.and U.constant_derivative)
  obtain ⟨v,hv⟩ := isOpen_ball.exists_eq_add_of_fderiv_eq (convex_ball a r).isPreconnected
    (show DifferentiableOn ℝ f (ball a r) from
      fun x hx => (h x hx).1.differentiableWithinAt) D.differentiable.differentiableOn
    (fun x hx => (h x hx).2.trans D.hasFDerivAt.fderiv.symm)
  exact ⟨L,v,mem_of_superset (ball_mem_nhds a hr) (fun x hx => hv hx)⟩

end BerryTabor.TorusTransition
