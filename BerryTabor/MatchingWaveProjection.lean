module

public import BerryTabor.MatchingWaveDiscrete

@[expose] public section


/-!
# Uniform comparison of entire spectral subspaces

A norm-small perturbation controls the dimension of any finite
spectral window, independently of its cardinality. The bound respects
the exact multiplicities even when levels coalesce.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P Q : H →ₗ.[ℂ] H} {c r R ε : ℝ}

/-- The domain of the reference operator need not be the whole space. -/
def Within (P Q : H →ₗ.[ℂ] H) (ε : ℝ) : Prop :=
  ∃ δ : ℝ, δ < ε ∧ ∀ x : P.domain, ∃ y : Q.domain,
    (y : H) = x ∧ ‖Q y - P x‖ ≤ δ * ‖(x : H)‖

theorem within_perturbed {κ : Type} (b : HilbertBasis κ ℂ H) (a : κ → ℝ)
    {B C : H →L[ℂ] H} (he : ‖C-B‖ < ε) :
    Within (perturbed b a B) (perturbed b a C) ε := by
  refine ⟨_,he,fun x => ⟨x,rfl,?_⟩⟩
  change ‖C x + multiplier b a x - (B x + multiplier b a x)‖ ≤ _
  rw [add_sub_add_right_eq_sub]
  exact (C-B).le_opNorm _

def windowLinear {κ : Type} (b : HilbertBasis κ ℂ H) (t : Finset κ) : H →ₗ[ℂ] H where
  toFun := window b t
  map_add' x y := by simp [window,inner_add_right,add_smul,Finset.sum_add_distrib]
  map_smul' z x := by simp [window,inner_smul_right,Finset.smul_sum,mul_smul]

variable [CompleteSpace H]

namespace DiscreteBasis

variable (D : DiscreteBasis P) (E : DiscreteBasis Q) (hp : IsSelfAdjoint P)
    (hq : IsSelfAdjoint Q)

theorem coeff (hp : IsSelfAdjoint P) (x : P.domain) (i : D.Index) :
    inner ℂ (D.basis i) (P x) = (D.level i : ℂ) * inner ℂ (D.basis i) (x : H) :=
  weak_eigenvector P hp ⟨_,D.dom i⟩ x (D.eigen i)

include hp in
theorem spectral_upper {s : Finset D.Index} (hr : 0 ≤ r)
    (ho : ∀ i ∈ s, |c - D.level i| ≤ r) (x : P.domain)
    (hx : ∀ i ∉ s, inner ℂ (D.basis i) (x : H) = 0) :
    ‖P x - (c : ℂ) • (x : H)‖ ≤ r * ‖(x : H)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow]
  refine hasSum_le ?_ (parseval D.basis (P x - (c : ℂ) • (x : H)))
    ((parseval D.basis (x : H)).mul_left (r ^ 2))
  intro i
  simp only [inner_sub_right,inner_smul_right,D.coeff hp,← sub_mul,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm (D.level i) c,mul_pow]
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (abs_nonneg _) hr).mpr (ho i hi)) (sq_nonneg _)
  simp [hx i hi]

/-- It suffices to control the difference on the source spectral subspace. -/
def WithinOn (Q : H →ₗ.[ℂ] H) (ε : ℝ) (s : Finset D.Index) : Prop :=
  ∃ δ : ℝ, δ < ε ∧ ∀ x : P.domain, (∀ i ∉ s, inner ℂ (D.basis i) (x : H) = 0) →
    ∃ y : Q.domain, (y : H) = x ∧ ‖Q y - P x‖ ≤ δ * ‖(x : H)‖

omit [CompleteSpace H] in
theorem withinOn (hn : Within P Q ε) (s : Finset D.Index) : D.WithinOn Q ε s := by
  obtain ⟨δ,hδ,ha⟩ := hn
  exact ⟨δ,hδ,fun x _ => ha x⟩

include hp hq

theorem projection_injective {s : Finset D.Index} {t : Finset E.Index}
    (hn : D.WithinOn Q ε s)
    (hr : 0 ≤ r) (he : 0 < ε) (ho : ∀ i ∈ s, |c - D.level i| ≤ r)
    (ho' : ∀ i ∉ t, r+ε ≤ |c - E.level i|)
    (x : P.domain) (hx : ∀ i ∉ s, inner ℂ (D.basis i) (x : H) = 0)
    (hz : window E.basis t (x : H) = 0) : (x : H) = 0 := by
  by_contra hne
  obtain ⟨δ,hδ,ha⟩ := hn
  obtain ⟨y,hy,hu⟩ := ha x hx
  have hl := window_error E.basis E.level t (y : H) (Q y) c (r+ε) (by positivity)
    ho' (E.coeff hq y)
  rw [hy,hz,sub_zero] at hl
  have heq : Q y - (c : ℂ) • (x : H) =
      Q y - P x + (P x - (c : ℂ) • (x : H)) := by abel
  rw [heq] at hl
  have hh : r + δ < r + ε := by linarith
  apply (not_le_of_gt (mul_lt_mul_of_pos_right hh (norm_pos_iff.mpr hne)))
  rw [add_comm r δ,add_mul δ r]
  exact hl.trans ((norm_add_le _ _).trans (add_le_add hu (D.spectral_upper hp hr ho x hx)))

theorem projected_card {s : Finset D.Index} {t : Finset E.Index}
    (hn : D.WithinOn Q ε s)
    (hr : 0 ≤ r) (he : 0 < ε) (ho : ∀ i ∈ s, |c - D.level i| ≤ r)
    (ho' : ∀ i ∉ t, r+ε ≤ |c - E.level i|) : s.card ≤ t.card := by
  let v : ↥s → H := fun i => D.basis i.val
  let p := windowLinear E.basis t
  have hi : LinearIndependent ℂ (fun i => p (v i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    have hz : p (∑ i, w i • v i) = 0 := by
      rw [map_sum]
      simpa only [map_smul] using hw
    have hx : ∀ i ∉ s, inner ℂ (D.basis i) (∑ j, w j • v j) = 0 := by
      intro i hi
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro j _
      have hne : i ≠ j.val := fun e => hi (e.symm ▸ j.property)
      rw [inner_smul_right]
      exact (congrArg (w j * ·) (D.basis.orthonormal.inner_eq_zero hne)).trans (mul_zero _)
    have hdom : (∑ j, w j • v j) ∈ P.domain :=
      P.domain.sum_mem fun j _ => P.domain.smul_mem _ (D.dom j.val)
    have hn' := projection_injective D E hp hq hn hr he ho ho' ⟨_,hdom⟩ hx hz
    exact Fintype.linearIndependent_iff.mp
      (D.basis.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective) w hn'
  obtain ⟨m,hm⟩ := matching_of_independent_spans E.basis (fun _ => t) hi
    (fun i => window_mem E.basis t (v i))
  have emb : ↥s ↪ ↥t :=
    ⟨fun i => ⟨m i,hm i⟩,fun _ _ h => m.injective (congrArg Subtype.val h)⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_embedding emb

theorem interval_card {s : Finset D.Index} {t : Finset E.Index}
    (hn : D.WithinOn Q ε s)
    {a b : ℝ} (hab : a ≤ b) (he : 0 < ε)
    (ho : ∀ i ∈ s, D.level i ∈ Icc a b)
    (ho' : ∀ i, E.level i ∈ Icc (a-ε) (b+ε) → i ∈ t) : s.card ≤ t.card := by
  apply projected_card D E hp hq hn (c := (a+b)/2) (r := (b-a)/2) (by linarith) he
  · intro i hi
    rw [abs_le]
    constructor <;> linarith [(ho i hi).1,(ho i hi).2]
  · intro i hi
    by_contra ht
    rw [not_le,abs_lt] at ht
    exact hi (ho' i ⟨by linarith [ht.2],by linarith [ht.1]⟩)

end DiscreteBasis
end BerryTabor.Toroidal
