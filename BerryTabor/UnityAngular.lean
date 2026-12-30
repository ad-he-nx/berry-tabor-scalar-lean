module

public import BerryTabor.UnityExpansion

@[expose] public section


/-! # The angular density of two actual amplitudes is their profile product. -/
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

open FourierLocal Angular
variable {a : L.W.Column} {b : R.W.Column} {g h : Angle d × E d → ℂ}

theorem Site.Profile.common (hl : L.Profile a g) (hr : R.Profile b h)
    {x : E d × E d} (hx : x.2 ∈ D) (hc : x.1 ∈ cell L.origin)
    (hn : conj (g (down x)) * h (down x) ≠ 0) : L.both R x := by
  have hx' : x ∈ univ ×ˢ D := ⟨mem_univ _,hx⟩
  have h₀ : g (down x) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mp (left_ne_zero_of_mul hn)
  obtain ⟨k,hk⟩ := hl.active _ hx' h₀
  have he := (down_eq hx' (L.inside hk)).mpr ⟨k,rfl⟩
  have he' := section_down L.origin (L.cell_origin hk)
  rw [he,section_down L.origin hc] at he'
  exact ⟨he'.symm ▸ hk,hr.active _ hx' (right_ne_zero_of_mul hn)⟩

namespace Connection
variable (T : Connection L R) {p : Arena d → ℂ} {ρ : Angle d × E d → ℂ}

theorem trace_cell (hl : L.Profile a g) (hr : R.Profile b h)
    (he : ∀ x, L.both R x → p (L.point R x) = T.raw a b x * ρ (down x))
    {x : E d × E d} (hx : x.2 ∈ D) (hc : x.1 ∈ cell L.origin) :
    T.trace p x = conj (g (down x)) * h (down x) * ρ (down x) := by
  rw [trace]
  split
  next hh =>
    rw [he _ hh,T.graph_product hl hr hh,mul_assoc, mul_div_cancel_left₀ _
      (T.denominator_ne hh)]
  next hh =>
    have hz : conj (g (down x)) * h (down x) = 0 := by
      by_contra hn
      exact hh (hl.common hr hx hc hn)
    rw [hz,zero_mul]

theorem angular (hl : L.Profile a g) (hr : R.Profile b h)
    (hp : ContDiff ℝ ∞ p) (hk : HasCompactSupport p)
    (hi : ∀ u ∈ tsupport p, leftMixed u ∈ L.G.D ∧ rightMixed u ∈ R.G.D)
    (he : ∀ x, L.both R x → p (L.point R x) = T.raw a b x * ρ (down x)) :
    Nonempty (Expansion c.offset D (Integral.matrix c.offset T.φ p)
      (fun x => conj (g x) * h x * ρ x)) := by
  obtain ⟨n,f,hf,hs,ht⟩ := T.split hp hk hi
  refine ⟨⟨n,f,hf,fun x hx => ?_⟩⟩
  choose v hv he' using fun i => diagonal_cell L (f i).result
    (fun y hy => (hs i y hy).1) x
  refine ⟨fun _ => L.origin,v,hv,fun t => ?_⟩
  let y := (rep L.origin t,x)
  have hy : down y = (t,x) := down_section L.origin (t,x)
  have hu := T.trace_cell hl hr he (x := y) hx (rep_mem L.origin t)
  rw [hy] at hu
  exact (Finset.sum_congr rfl fun i _ => he' i t).trans ((ht y).trans hu)

end Connection
end BerryTabor.Canonical.Unity
