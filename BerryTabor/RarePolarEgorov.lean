module

public import BerryTabor.RarePolarRange

@[expose] public section


/-!
# Unitarization and Egorov from the two raw graph compressions

Here the Hilbert spaces may be arbitrary. The norm remainders for
the words in G=A*A and C=A*PA are obtained in the Weyl calculus in
the next step. The reverse defect is estimated by ellipticity of A*
on the two relevant ranges, with both test inputs localized.
-/

open Filter Topology

noncomputable section

namespace BerryTabor.Polar
open Symbol
open ContinuousLinearMap (adjoint)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {P : ℝ → Y →ₗ.[ℂ] Y} {A L : Map F Y} {T Q B : Family (Operators F)}
    {d K : ℕ}

theorem corrected_gram (A : Map F Y) (K : ℕ) :
    let G := pair A A
    let N := correction K G
    pair (corrected K A) (corrected K A) = G*N*N := by
  let G := pair A A
  let N := correction K G
  have he : star N = N := selfAdjoint (gram_self A) K
  change _ = G*N*N
  rw [← commute G K]
  change _ = N*G*N
  conv_rhs => lhs; lhs; rw [← he]
  funext h
  change adjoint ((A h).comp (N h)) ∘L ((A h).comp (N h)) = _
  rw [ContinuousLinearMap.adjoint_comp]
  rfl

theorem corrected_apply (A L : Map F Y) (K : ℕ) (h : ℝ) (x : F) :
    let N := correction K (pair A A)
    adjoint (corrected K A h) (L h (N h x)) = (N*pair A L*N) h x := by
  let N := correction K (pair A A)
  have he : adjoint (N h) = N h :=
    congrFun (show star N = N from selfAdjoint (gram_self A) K) h
  change adjoint ((A h).comp (N h)) (L h (N h x)) = _
  rw [ContinuousLinearMap.adjoint_comp,he]
  rfl

theorem reverse_estimate (he : Elliptic K A L B)
    (ht : Remainder 0 T)
    (hg : Remainder 0 (pair A A))
    (hc : Remainder 0 (pair A L)) :
    let G := pair A A
    let C := pair A L
    let N := correction K G
    let W := N*C*N
    Remainder K ((1-B)*(N*T)) →
    Remainder K ((1-B)*((N*W)*T)) →
    Remainder K ((1-G*N*N)*((C*N)*T)) →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x,
      ‖L h (N h (T h x)) - corrected K A h (W h (T h x))‖ ≤ R*h^K*‖x‖ := by
  intro G C N W hx hz hr
  have hn : Remainder 0 N := bounded_eval hg _
  have hw : Remainder 0 W := (hn.mul hc).mul hn
  have hi : C*(N*T) - G*((N*W)*T) = (1-G*N*N)*((C*N)*T) := by
    dsimp only [W]
    rw [sub_mul,one_mul]
    simp only [mul_assoc]
  rw [← hi] at hr
  exact he.estimate (hn.mul ht) ((hn.mul hw).mul ht) hx hz hr

theorem conjugation (hgph : Graph P A L) (he : Elliptic (order d) A L B)
    (ht : Remainder 0 T)
    (hg : Remainder 0 (pair A A))
    (hc : Remainder 0 (pair A L)) :
    let G := pair A A
    let C := pair A L
    let N := correction (order d) G
    let W := N*C*N
    Remainder (order d) (W-Q) →
    Remainder (order d) ((1-G*N*N)*T) →
    Remainder (order d) ((1-B)*(N*T)) →
    Remainder (order d) ((1-B)*((N*W)*T)) →
    Remainder (order d) ((1-G*N*N)*((C*N)*T)) →
    EgorovEstimate d P Q T (corrected (order d) A) := by
  intro G C N W hq hf hx hz hr
  let U := corrected (order d) A
  obtain ⟨R,hR,hr⟩ := reverse_estimate he ht hg hc hx hz hr
  obtain ⟨Z,hZ,hz⟩ := hf.weaken (show d+1 ≤ order d by unfold order; omega)
  obtain ⟨R',hR',hq⟩ := hq.mul ht
  obtain ⟨E,hE,hu⟩ := corrected_bound hg (order d)
  have hg' : pair U U = G*N*N := corrected_gram A _
  rw [← hg'] at hz
  refine ⟨E,R+R',Z,hE,by positivity,hZ,?_⟩
  filter_upwards [hr,hz,hq,hu,hgph.acts,self_mem_nhdsWithin] with h hr hz hq hu hl (hp : 0 < h)
  have hd (x : F) : U h (T h x) ∈ (P h).domain := (hl (N h (T h x))).choose
  have hl' (x : F) : P h ⟨_,hd x⟩ = L h (N h (T h x)) := (hl _).choose_spec
  refine ⟨hu,hd,fun x => application hz x,?_,?_⟩
  · intro x
    rw [hl',corrected_apply]
    exact (hr x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR') (by positivity)) (norm_nonneg _))
  · intro x
    rw [hl',corrected_apply]
    refine le_trans (application hq x) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hR) (by positivity)) (norm_nonneg _)

end BerryTabor.Polar
