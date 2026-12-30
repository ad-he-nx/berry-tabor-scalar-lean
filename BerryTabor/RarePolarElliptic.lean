module

public import BerryTabor.RarePolarClass
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section


/-!
# Elliptic estimates by a finite geometric sum

The operator D = I − AA* gains one order on the specified class of
localized graph operators. Recover the physical vector as a finite
geometric sum applied to A* of that vector plus D^K of the vector.
This obtains the all-orders range estimate from the principal test.
-/

open Filter Topology

noncomputable section

namespace BerryTabor.Polar
open Symbol
open ContinuousLinearMap (adjoint)

variable {F Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A L : Map F Y} {B : Family (Operators F)}

omit [CompleteSpace Y] [CompleteSpace F] in
theorem small.zero_bound {T : Map F Y} (h : small 0 T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖T h‖ ≤ C := by
  simpa only [small,pow_zero,mul_one] using h

theorem bounded_defect (hA : small 0 A) : Remainder 0 (defect A) := by
  obtain ⟨C,hC,hc⟩ := hA.zero_bound
  refine ⟨‖(1 : Operators Y)‖+C*C,by positivity,?_⟩
  filter_upwards [hc] with h hh
  rw [defect,Pi.sub_apply,pow_zero,mul_one]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact mul_le_mul hh hh (norm_nonneg _) hC

omit [CompleteSpace F] [CompleteSpace Y] in
theorem outside {Q : Operators Y} {T : F →L[ℂ] Y} {C : Operators F} {u v r : ℝ}
    (hu : ‖Q‖ ≤ u) (hv : ‖T‖ ≤ v) (hr : ‖Q.comp (T.comp C)‖ ≤ r) (x : F) :
    ‖Q (T x)‖ ≤ u*v*‖x-C x‖+r*‖x‖ := by
  have he : Q (T x) = Q (T (x-C x)) + Q (T (C x)) := by rw [map_sub,map_sub,sub_add_cancel]
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hh := (Q.opNorm_comp_le T).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
    exact ((Q.comp T).le_opNorm _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  · exact ((Q.comp (T.comp C)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

omit [CompleteSpace F] [CompleteSpace Y] in
private theorem collect {a b c e R S h x y z u v : ℝ}
    (ha : a ≤ e) (hb : b ≤ e) (hc : c ≤ e)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a*x + ((b*y + R*h*u)+(c*z + S*h*v)) ≤ e*(x+y+z)+(R+S)*h*(u+v) := by
  calc
    _ ≤ e*x + ((e*y + R*h*u)+(e*z + S*h*v)) := by gcongr
    _ ≤ e*(x+y+z)+(R+S)*h*(u+v) := by
      nlinarith [show 0 ≤ R*h*v by positivity, show 0 ≤ S*h*u by positivity]

theorem elliptic_of_powers (K : ℕ) (ha : small 0 A) (hl : small 0 L)
    (ha' : small K (post (defect A ^ K) (after A B)))
    (hl' : small K (post (defect A ^ K) (after L B))) :
    Elliptic K A L B := by
  let G := defect A
  let J := ∑ i ∈ Finset.range K, G^i
  have hd := bounded_defect ha
  have hj : Remainder 0 J := Remainder.sum _ (fun i _ => bounded_power hd i)
  have he : J*(1-G) = 1-G^K := geom_sum_mul_neg G K
  obtain ⟨a,ha,ha'₀⟩ := ha.zero_bound
  obtain ⟨l,hl,hl'₀⟩ := hl.zero_bound
  obtain ⟨b,hb,hb'⟩ := bounded_power hd K
  obtain ⟨j,hj,hj'⟩ := hj
  obtain ⟨R,hR,hr⟩ := hl'
  obtain ⟨S,hS,hs⟩ := ha'
  let E := max (j*a) (max (b*l) (b*a))
  refine ⟨E,R+S,by unfold E; positivity,by positivity,?_⟩
  filter_upwards [ha'₀,hl'₀,hb',hj',hr,hs,self_mem_nhdsWithin] with h hA hL hB hJ hr hs (hp : 0 < h)
  rw [pow_zero,mul_one] at hB hJ
  intro x y
  let w := L h x - A h y
  have hrec : w = J h (A h (adjoint (A h) w)) + ((G^K) h) w := by
    have hu : 1-G = fun t => (A t).comp (adjoint (A t)) := sub_sub_cancel 1 _
    have ht := congrFun he h
    rw [hu] at ht
    have hx : J h (A h (adjoint (A h) w)) = w - ((G^K) h) w := DFunLike.congr_fun ht w
    rw [hx,sub_add_cancel]
  have hmain : ‖J h (A h (adjoint (A h) w))‖ ≤ j*a*‖adjoint (A h) w‖ := by
    have ht := ((J h).opNorm_comp_le (A h)).trans (mul_le_mul hJ hA (norm_nonneg _) hj)
    exact (((J h).comp (A h)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hrem : ‖((G^K) h) w‖ ≤ (b*l*‖x-B h x‖+R*h^K*‖x‖) + (b*a*‖y-B h y‖+S*h^K*‖y‖) := by
    rw [show w = L h x - A h y from rfl,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (outside hB hL hr x) (outside hB hA hs y))
  refine le_trans (congrArg norm hrec).le ?_
  refine ((norm_add_le _ _).trans (add_le_add hmain hrem)).trans ?_
  exact collect (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hR hS (by positivity)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

theorem GraphClass.elliptic {Z : Type} (C : GraphClass A Z) (K : ℕ)
    (ha : small 0 A) (hl : small 0 L) (hb : after A B ∈ C.ops) (hc : after L B ∈ C.ops) :
    Elliptic K A L B :=
  elliptic_of_powers K ha hl (C.gain hb K) (C.gain hc K)

end BerryTabor.Polar
