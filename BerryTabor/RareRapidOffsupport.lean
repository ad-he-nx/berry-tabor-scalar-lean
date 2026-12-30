module

public import BerryTabor.RareRapidShrink

@[expose] public section


/-!
# Rapid agreement of operators on the support of a cutoff

Two compact Weyl expansions whose coefficients agree as germs on the
support of an action multiplier are equal modulo a norm remainder after
that multiplier. The proof uses the infinite-harmonic composition estimate
and locality of every Taylor term.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Symbol

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {K : ℕ} {a b : Modes J E L} {χ : J → E → ℝ}

omit [InnerProductSpace ℝ E] in
private theorem principal_zero {j : J} {x : E} (hx : x ∉ tsupport (χ j)) :
    AgreeAt j j x (Symbol.principal χ L) 0 := by
  unfold AgreeAt
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  funext k
  change χ j y = 0 at hy
  simp [Symbol.principal,hy]

private theorem same_product (he : ∀ j x, x ∈ tsupport (χ j) → AgreeAt j j x a b) :
    productTerm a (Symbol.principal χ L) = productTerm b (Symbol.principal χ L) := by
  funext i j x k
  by_cases hx : x ∈ tsupport (χ j)
  · exact ((he j x hx).productTerm (b := Symbol.principal χ L)
      (b' := Symbol.principal χ L) EventuallyEq.rfl i).eq k
  · have hh (u : Modes J E L) : productTerm u (Symbol.principal χ L) i j x k = 0 := by
      have ht := (AgreeAt.productTerm (a := u) (a' := u) (j := j) (j' := j)
        EventuallyEq.rfl (principal_zero hx) i).eq k
      rwa [productTerm_zero_right] at ht
    exact (hh a).trans (hh b).symm

variable [Fintype J] [FiniteDimensional ℝ E] [DiscreteTopology L] (θ : ℝ → J → E)
    (hs : ∀ j, ContDiff ℝ ∞ (χ j)) (hc : ∀ j, HasCompactSupport (χ j))

include hs hc

theorem quant_offsupport (ha : RapidModes a) (hb : RapidModes b)
    (he : ∀ j x, x ∈ tsupport (χ j) → AgreeAt j j x a b) (K : ℕ) :
    Remainder K (fun h => (quant θ h a - quant θ h b) * diagonal θ χ h) := by
  have hn := (Nice.principal L hs hc).rapidModes
  have ht := (compose θ K ha hn).sub (compose θ K hb hn)
  rw [same_product he,sub_sub_sub_cancel_right] at ht
  simpa only [diagonal,sub_mul,Pi.sub_def] using ht

theorem expand_offsupport {p q : ℕ → Modes J E L}
    (hp : ∀ i, RapidModes (p i)) (hq : ∀ i, RapidModes (q i))
    (he : ∀ j x, x ∈ tsupport (χ j) → ∀ i < K, AgreeAt j j x (p i) (q i)) :
    Remainder K ((expand θ K p - expand θ K q) * actionCut θ K χ) := by
  rw [actionCut_eq θ hs hc]
  let r (i : ℕ) := fun h =>
    (quant θ h (p i) - quant θ h (q i)) * diagonal θ (shape K χ) h
  have heq : (expand θ K p - expand θ K q) * diagonal θ (shape K χ) =
      ∑ i ∈ Finset.range K, liftPower i (r i) := by
    funext h
    simp only [expand,Pi.mul_apply,Pi.sub_apply,Finset.sum_apply,liftPower,r,
      ← Finset.sum_sub_distrib,Finset.sum_mul,smul_sub,sub_mul]
    rfl
  rw [heq]
  refine Remainder.sum _ fun i hi => (lift_order i ?_).weaken (Nat.le_add_left K i)
  exact quant_offsupport θ (shape_smooth hs K) (shape_compact hc K)
    (hp i) (hq i) (fun j x hx => he j x (shape_support χ K j hx) i (Finset.mem_range.mp hi)) K

end BerryTabor.Toroidal.RapidModes
