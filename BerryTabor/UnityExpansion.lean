module

public import BerryTabor.UnityFactors

@[expose] public section


/-!
# Finite sums of readings with prescribed angular traces

The same split is used for all orders. The action domain is only a
constraint on where the principal identity is asserted.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
open FourierLocal Angular
abbrev MatrixValues (d : ℕ) := ℝ → Label d → Label d → ℂ

structure Expansion (θ : Offset d) (D : Set (E d)) (X : MatrixValues d)
    (g : Angle d × E d → ℂ) where
  n : ℕ
  parts : Fin n → Term d
  error : ∀ N, Decomposition N θ X parts
  angular : ∀ x ∈ D, ∃ (o : Fin n → Rare.Box.Point d) (v : Fin n → C(Angle d,ℂ)),
    (∀ i, FourierLocal.Lift (v i) (fun y => (parts i).result.b ((0,x,x),y)) (o i)) ∧
    ∀ t, ∑ i, v i t = g (t,x)

namespace Expansion
variable {θ : Offset d} {g g' : Angle d × E d → ℂ} {X Y : MatrixValues d}
    {U : Set (E d)} {J : Type*} [Fintype J]

def change (H : Expansion θ D X g) (hu : U ⊆ D)
    (he : ∀ h : ℝ, 0 < h → ∀ z w, Y h z w = X h z w)
    (hg : ∀ x ∈ U, ∀ t, g (t,x) = g' (t,x)) : Expansion θ U Y g' where
  n := H.n
  parts := H.parts
  error N := by
    obtain ⟨C,hC,hc⟩ := H.error N
    refine ⟨C,hC,?_⟩
    filter_upwards [hc,self_mem_nhdsWithin] with h hh (hp : 0 < h) z w
    rw [he h hp z w]
    exact hh z w
  angular x hx := by
    obtain ⟨o,v,hv,ht⟩ := H.angular x (hu hx)
    exact ⟨o,v,hv,fun t => (ht t).trans (hg x hx t)⟩

def sum {X : J → MatrixValues d} {g : J → Angle d × E d → ℂ}
    (A : ∀ i, Expansion θ D (X i) (g i)) :
    Expansion θ D (∑ i, X i) (∑ i, g i) := by
  classical
  let I := (i : J) × Fin (A i).n
  let e := Fintype.equivFin I
  let f (z : I) := (A z.1).parts z.2
  refine ⟨_,f ∘ e.symm,fun N => ?_,fun x hx => ?_⟩
  · choose C hC hc using fun i => (A i).error N
    refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,?_⟩
    filter_upwards [eventually_all.mpr hc] with h hh z w
    let val (t : Term d) := t.U.contribution t.A h
      (Polar.actionPoint θ h (z+w)) (Polar.actionPoint θ h z)
    have he : ∑ l, val ((f ∘ e.symm) l) = ∑ i, ∑ j, val ((A i).parts j) := by
      rw [← e.sum_comp]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact Fintype.sum_sigma (fun x : I => val (f x))
    change ‖(∑ i, X i) h z w - ∑ l, val ((f ∘ e.symm) l)‖ ≤ _
    simp only [he,Finset.sum_apply,← Finset.sum_sub_distrib,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hh i z w)
  · choose o v hv ht using fun i => (A i).angular x hx
    refine ⟨fun l => o (e.symm l).1 (e.symm l).2,
      fun l => v (e.symm l).1 (e.symm l).2,fun l => hv _ _,fun t => ?_⟩
    let eval (z : I) := v z.1 z.2 t
    change (∑ l, eval (e.symm l)) = _
    rw [e.symm.sum_comp,Finset.sum_apply]
    exact (Fintype.sum_sigma eval).trans (Finset.sum_congr rfl fun i _ => ht i t)

end Expansion
end BerryTabor.Canonical.Unity
