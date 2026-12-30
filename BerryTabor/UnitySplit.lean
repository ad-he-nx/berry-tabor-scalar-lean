module

public import BerryTabor.UnityLocal

@[expose] public section


/-!
# Splitting the physical product while retaining its trace

A single finite split suffices for every order. The leftover amplitude
vanishes on the stationary set and its contribution is rapidly small.
-/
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
namespace Connection
variable (T : Connection L R)

theorem split {a : Arena d → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hi : ∀ u ∈ tsupport a, leftMixed u ∈ L.G.D ∧ rightMixed u ∈ R.G.D) :
    ∃ (n : ℕ) (f : Fin n → Term d),
      (∀ N, Decomposition N c.offset (Integral.matrix c.offset T.φ a) f) ∧
      (∀ i y, (f i).result.b (diagPoint y) ≠ 0 → L.both R y) ∧
      (∀ y, (∑ i, (f i).result.b (diagPoint y)) = T.trace a y) := by
  classical
  let K := {u | u ∈ tsupport a ∧ stationary T.φ u}
  have hw (u : K) :
      ∃ V ∈ 𝓝 u.val, ∀ b : Arena d → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
        tsupport b ⊆ V → T.Recognized b := by
    obtain ⟨hl,hr⟩ := hi _ u.property.1
    obtain ⟨hx,he⟩ := T.locate u.property.2 hl hr
    rw [he]
    exact T.localize hx
  choose V hV hterm using hw
  let O (u : Arena d) := if hu : u ∈ K then V ⟨u,hu⟩ else univ
  have ho (u : Arena d) (hu : u ∈ tsupport a) (hs : stationary T.φ u) : O u ∈ 𝓝 u := by
    rw [show O u = V ⟨u,⟨hu,hs⟩⟩ from dite_eq_left _]
    exact hV ⟨u,hu,hs⟩
  obtain ⟨n,y,b,r,hy,hb,hr,hk,_,hn,he⟩ :=
    LocalCut.split ha hc (Integral.closed T.smooth_phase) ho
  have hh (i : Fin n) : T.Recognized (b i) := by
    apply hterm ⟨y i,hy i⟩ _ (hb i).1 (hb i).2.1
    rw [← show O (y i) = V ⟨y i,hy i⟩ from dite_eq_left (hy i)]
    exact (hb i).2.2.trans inter_subset_left
  choose f hf ht using hh
  refine ⟨n,f,?_,?_,?_⟩
  · intro N
    obtain ⟨B,hB,he'⟩ := away T.smooth_phase hr hk hn (N + Polar.loss d)
    refine ⟨B,hB,?_⟩
    filter_upwards [he',self_mem_nhdsWithin] with h hh (hp : 0 < h) z w
    let I := Polar.actionPoint c.offset h (z+w)
    let J := Polar.actionPoint c.offset h z
    have hu (i : Fin n) : Integral.value T.φ (b i) h I J =
        (f i).U.contribution (f i).A h I J := ht i h hp z w
    change ‖Integral.value T.φ a h I J - ∑ i, (f i).U.contribution (f i).A h I J‖ ≤ _
    rw [split_value b T.smooth_phase hr hk (fun i => (hb i).1) (fun i => (hb i).2.1) he,
      Finset.sum_congr rfl (fun i _ => hu i),add_sub_cancel_right]
    exact hh I J
  · intro i y h
    by_contra hy'
    exact h ((hf i y).trans (by simp [trace,hy']))
  · intro y
    rw [T.trace_split hn he]
    exact Finset.sum_congr rfl (fun i _ => hf i y)

end Connection
end BerryTabor.Canonical.Unity
