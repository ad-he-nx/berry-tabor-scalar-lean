module

public import BerryTabor.RarePolarSupport

@[expose] public section


/-!
# Localizing a full Weyl word on a smaller diagonal cutoff

An intermediate action cutoff equals one on the incoming support and
is itself absorbed exactly by the larger multiplier. The power estimate
for the intermediate cutoff then bounds the leakage through the larger
one to the full required order.
-/

open Filter Set Topology

noncomputable section

namespace BerryTabor.Polar

open Symbol IntegralActions Toroidal.RapidModes
open Toroidal (Operator Offset)

variable {d K : ℕ} {S D D' : Set (Space d)} {p : Series d}
    {θ : Offset d} {T : Family (Operator d)}

def cutSeq (K : ℕ) (a : TestCut D) : Series d :=
  Toroidal.mono K 0 (Symbol.principal (fun _ => a.χ) (lattice d))

def Covers (b : TestCut D') (a : TestCut D) : Prop :=
  ∀ x ∈ tsupport a.χ, b.χ =ᶠ[𝓝 x] 1

theorem cut_rep (θ : Offset d) (K : ℕ) (a : TestCut D) :
    Represents θ K (a.A θ) (cutSeq K a) := by
  have hh := basic_rep θ K 0 a.nice.rapidModes (Uniform.of_nice a.nice)
  have he : Toroidal.basic θ 0 (Symbol.principal (fun _ => a.χ) (lattice d)) = a.A θ := by
    funext h
    simp [TestCut.A,multiplierCut,Toroidal.RapidModes.diagonal,Toroidal.basic,Toroidal.liftPower]
  rw [he] at hh
  exact hh

theorem cut_support (K : ℕ) (a : TestCut D) : Within (cutSeq K a) (tsupport a.χ) := by
  intro x hx i
  unfold AgreeAt
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  change a.χ y = 0 at hy
  funext k
  unfold cutSeq Toroidal.mono
  split <;> simp [Symbol.principal,hy]

theorem cut_unit {b : TestCut D'} (hb : ∀ x ∈ S, b.χ x = 1) (hK : 0 < K) :
    UnitOn (cutSeq K b) S := by
  intro x hx
  funext k
  simp [cutSeq,Toroidal.mono,hK,Symbol.principal,oneMode,hb x hx]

theorem localized (hK : 0 < K) {a : TestCut D} {b : TestCut D'} (hb : Covers b a)
    (ht : Represents θ K T p) (hs : Within p (tsupport a.χ)) :
    Remainder K ((1-b.A θ)*T) := by
  obtain ⟨χ,hχ,hc,hin,hn⟩ := smooth_smaller a.compact
    (U := {x | b.χ x = 1}) (fun x hx => hb x hx)
  let c : TestCut (univ : Set (Space d)) := ⟨χ,hχ,hc,subset_univ _⟩
  let e : TestCut (univ : Set (Space d)) := ⟨b.χ,b.smooth,b.compact,subset_univ _⟩
  have hv : b.A θ * c.A θ = c.A θ :=
    funext fun h => e.absorb c θ (fun _ hx => hin hx) h
  have hpow (m : ℕ) : (1-b.A θ) * (1-c.A θ)^m = (1-b.A θ) := by
    induction m with
    | zero => rw [pow_zero,mul_one]
    | succ m ih => rw [pow_succ,← mul_assoc,ih,mul_sub,mul_one,sub_mul,one_mul,hv,sub_self,sub_zero]
  have hr := local_power (cut_rep θ K c) ht
    (cut_unit (fun x hx => (hn x hx).eq_of_nhds) hK) hs
  have hi : Remainder 0 (1 : Family (Operator d)) := by
    simpa only [pow_zero] using bounded_power (b.bound θ) 0
  have hh := (hi.sub (b.bound θ)).mul hr
  rwa [Nat.zero_add,← mul_assoc,hpow] at hh

theorem word_localized (hK : 0 < K) {a : TestCut D} {b : TestCut D'} (hb : Covers b a)
    (ht : Represents θ K T p) : Remainder K ((1-b.A θ)*(T*a.A θ)) :=
  localized hK hb (ht.mul (cut_rep θ K a)) ((cut_support K a).mul p K)

end BerryTabor.Polar
