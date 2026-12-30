module

public import BerryTabor.DivisionClassicalFormula
public import BerryTabor.UnityOperatorExtension

@[expose] public section


/-!
# Linearity of the local Fourier integral on smooth compact tests
-/

noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary Set Filter Topology MeasureTheory IntegralActions Function
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {a : E d × E d → ℂ} {ρ : Cut (E d)} {h : ℝ}
    {X M : Type} [MeasurableSpace M] {m : Measure M}
    {U : Source m d X} {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}


namespace Tail

open Division

def inputs (ρ : Cut (E d)) : Submodule ℂ (Amp d) where
  carrier := {u | tsupport (u : E d → ℂ) ⊆ tsupport ρ.val}
  zero_mem' := by
    change tsupport ((0 : Amp d) : E d → ℂ) ⊆ _
    simp
  add_mem' {u v} hu hv := by
    change tsupport (u : E d → ℂ) ⊆ tsupport ρ.val at hu
    change tsupport (v : E d → ℂ) ⊆ tsupport ρ.val at hv
    refine closure_minimal ?_ (isClosed_tsupport ρ.val)
    intro x hx
    by_contra hn
    have hu' : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hu h))
    have hv' : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hv h))
    exact hx (show u x + v x = 0 by rw [hu',hv',add_zero])
  smul_mem' c u hu := by
    change tsupport (u : E d → ℂ) ⊆ tsupport ρ.val at hu
    refine closure_minimal ?_ (isClosed_tsupport ρ.val)
    intro x hx
    by_contra hn
    have hu' : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hu h))
    exact hx (show c • u x = 0 by rw [hu',smul_zero])

def inputMap (ρ : Cut (E d)) : inputs ρ →ₗ[ℂ] PhysicalSpace d :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap.domRestrict (inputs ρ)

theorem integrable_full (ha : HasTemperateGrowth a) (h : ℝ) (u : Amp d) (x : E d) :
    Integrable (term a h u x) := by
  let g (z : ℝ × E d) := a (x,h • z.2) * Bilinear.oscillation 1 ⟪x,z.2⟫
  have ht := (ContinuousLinearMap.snd ℝ ℝ (E d)).hasTemperateGrowth
  have hg : HasTemperateGrowth g :=
    (ha.comp (Temp.pair (.const x) ((HasTemperateGrowth.const h).smul ht))).mul
      (Temp.osc (.const x) ht)
  exact Temp.integrable (𝓕 u) hg 0

theorem action_add (ha : HasTemperateGrowth a) (h : ℝ) (u v : Amp d) :
    action a h (u+v) = action a h u + action a h v := by
  funext x
  rw [Pi.add_apply,action,action,action,← integral_add (integrable_full ha h u x)
    (integrable_full ha h v x)]
  apply integral_congr_ae
  filter_upwards with t
  simp [term,add_mul]

theorem action_smul (a : E d × E d → ℂ) (h : ℝ) (u : Amp d) (c : ℂ) :
    action a h (c • u) = c • action a h u := by
  funext x
  rw [Pi.smul_apply,action,action,← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  simp [term,mul_assoc]

def testOutput (ρ : Cut (E d)) (h : ℝ) (a : E d × E d → ℂ) (ha : HasTemperateGrowth a)
    (hi : ∀ u : inputs ρ, MemLp (action a h u.val) 2 volume) :
    inputs ρ →ₗ[ℂ] PhysicalSpace d where
  toFun u := (hi u).toLp _
  map_add' u v := by
    exact ((hi (u+v)).toLp_congr ((hi u).add (hi v))
      (.of_forall fun x => congrFun (action_add ha h u.val v.val) x)).trans
        ((hi u).toLp_add (hi v))
  map_smul' c u := by
    exact ((hi (c • u)).toLp_congr ((hi u).const_smul c)
      (.of_forall fun x => congrFun (action_smul a h u.val c) x)).trans
        ((hi u).toLp_const_smul c)

end Tail
end BerryTabor.Canonical.Transport.Plane
