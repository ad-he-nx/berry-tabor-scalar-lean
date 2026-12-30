module

public import BerryTabor.RapidFormal
public import BerryTabor.RapidCalc

@[expose] public section


/-!
# Tracking all Weyl coefficients through the normal form

An iterated commutator is represented by the corresponding formal
commutator. Its exponential conjugation polynomial represents the full
conjugation because the Duhamel tail is a norm remainder of order K.
Thus the formal recursion tracks every coefficient through order K−1.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes.Formal
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {θ : ℝ → J → E} {K : ℕ} {Q X : Family (Op J L)} {H : Background J E}

omit [IsZLattice ℝ L] in
theorem rep_nested (p r : Formal J L)
    (hp : Represents θ K X (p.val H)) (hr : Represents θ K Q (r.val H)) (i : ℕ) :
    Represents θ K (nest X Q i) ((p.nested r K i).val H) := by
  induction i with
  | zero => exact hr
  | succ i ih =>
    exact hp.bracket ih

theorem rep_conjugate (p r : Formal J L)
    (hp : Represents θ K X (p.val H)) (hr : Represents θ K Q (r.val H))
    (hsk : ∀ h, X h ∈ skewAdjoint (Op J L)) :
    Represents θ K (rotate X Q) ((p.conjugate r K).val H) := by
  have hx : X ∈ (calculus θ K).ops := ⟨_,hp⟩
  have hq : Q ∈ (calculus θ K).ops := ⟨_,hr⟩
  have hb : Represents θ K (Calculus.polynomial X Q K) ((p.conjugate r K).val H) := by
    exact Represents.sum (Finset.range (K+1)) (x := fun i =>
      (i.factorial:ℝ)⁻¹ • nest X Q i) (u := fun i =>
      (i.factorial:ℝ)⁻¹ • (p.nested r K i).val H)
      (fun i _ => (p.rep_nested r hp hr i).smul _)
  exact hb.perturb ((calculus θ K).rotate_error hx hq hsk)

variable (p : Formal J L) {freq : J → E → E}
    (R : WeylRules (calculus (L := L) θ K) H freq) (hquant : R.quantize = basic θ)
    (he : ∀ j x k, inner ℝ k (freq j x) = fderiv ℝ (H j) x k)
    {δ : ℝ} {τ : ℕ}

include hquant he

theorem rep_steps (hp : Represents θ K Q (p.val H)) (hs : ∀ h, IsSelfAdjoint (Q h))
    (hδ : 0 < δ) (hτ : 0 < τ) (m : ℕ) (hm : m < K) :
    Represents θ K (twist (R.steps Q δ τ m) Q) ((p.steps K δ τ m).val H) := by
  induction m with
  | zero =>
    rw [WeylRules.steps,twist_one,steps]
    exact hp
  | succ m ih =>
    let W := R.steps Q δ τ m
    let r := p.steps K δ τ m
    let A := Symbol.multiplier freq δ τ ((calculus θ K).c (m+1) (twist W Q))
    have hr : Represents θ K (twist W Q) (r.val H) := ih (by omega)
    have hq : twist W Q ∈ (calculus θ K).ops := ⟨_,hr⟩
    obtain ⟨hx,hsk,_,ha⟩ := R.skew hq (hermitian_twist W hs) m hm δ hδ τ hτ
    have hnice : RapidModes A := by
      have h := (certificate hx).nice m
      rw [ha] at h
      exact h
    have hf : frequencies H = freq := by
      funext j x
      exact ext_inner_left ℝ fun k => (frequencies_inner H j x k).trans (he j x k).symm
    have hg : Represents θ K (R.quantize m A) ((r.generator K δ τ m).val H) := by
      have hc : (calculus θ K).c (m+1) (twist W Q) = r.val H (m+1) := congrFun hr.coeff_eq _
      change Represents θ K (R.quantize m A)
        (mono K m (Symbol.multiplier (frequencies H) δ τ (r.val H (m+1))))
      rw [hf,← hc,hquant]
      exact basic_rep θ _ _ hnice (by
        have h := (certificate hx).uniform m
        rw [ha] at h
        exact h)
    rw [WeylRules.steps,steps]
    change Represents θ K (twist (append W (R.quantize m A)) Q) ((r.advance K δ τ m).val H)
    rw [twist_append _ _ hsk]
    exact (r.generator K δ τ m).rep_conjugate r hg hr hsk

theorem coeff_steps (hop : Q ∈ (calculus θ K).ops)
    (hp : ∀ i, (calculus θ K).c i Q = p.val H i) (hs : ∀ h, IsSelfAdjoint (Q h))
    (hδ : 0 < δ) (hτ : 0 < τ) (m : ℕ) (hm : m < K) (i : ℕ) :
    (calculus θ K).c i (twist (R.steps Q δ τ m) Q) = (p.steps K δ τ m).val H i := by
  have hr := certificate hop
  rw [funext hp] at hr
  exact congrFun (p.rep_steps R hquant he hr hs hδ hτ m hm).coeff_eq i

end BerryTabor.Toroidal.RapidModes.Formal
