module

public import BerryTabor.MatchingWaveBase
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Module

@[expose] public section


/-!
# Single Fourier modes in toroidal Weyl quantization

The mode k acts by a shift of the integer frequency with the value
of the scalar symbol at the midpoint of the two actions.
-/

noncomputable section

namespace BerryTabor.Toroidal

open scoped ComplexConjugate

variable {J E : Type}

def Bounded (f : J → E → ℂ) : Prop := ∃ B : ℝ, ∀ j x, ‖f j x‖ ≤ B

variable {f g : J → E → ℂ}

theorem Bounded.bound (hf : Bounded f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, ‖f j x‖ ≤ B := by
  obtain ⟨B,hB⟩ := hf
  exact ⟨max 0 B,le_max_left _ _,fun j x => (hB j x).trans (le_max_right _ _)⟩

theorem Bounded.add (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun j x => f j x + g j x) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  exact ⟨A+B,fun j x => (norm_add_le _ _).trans (add_le_add (hA j x) (hB j x))⟩

theorem Bounded.smul (hf : Bounded f) (a : ℂ) : Bounded (fun j x => a * f j x) := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨‖a‖ * A,fun j x => (norm_mul a _).trans_le
    (mul_le_mul_of_nonneg_left (hA j x) (norm_nonneg _))⟩

theorem Bounded.conj (hf : Bounded f) : Bounded (fun j x => conj (f j x)) := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨A, fun j x => (Complex.norm_conj _).trans_le (hA j x)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Submodule ℤ E}

omit [NormedSpace ℝ E] in
theorem Bounded.product (hf : Bounded f) (hg : Bounded g) (u v : E) :
    Bounded (fun j x => f j (x+u) * g j (x-v)) := by
  obtain ⟨A,h₁,hA⟩ := hf.bound
  obtain ⟨B,_,hB⟩ := hg.bound
  refine ⟨A*B,fun j x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hA j _) (hB j _) (norm_nonneg _) h₁

variable (θ : ℝ → J → E) (h : ℝ) (k : L)

def mid (j : J) (n : L) : E := h • ((n:E) + θ h j) + (h/2) • (k:E)

def back : J × L ≃ J × L :=
  (Equiv.refl J).prodCongr (Equiv.subRight k)

def sample (f : J → E → ℂ) (i : J × L) := f i.1 (mid θ h k i.1 i.2)

open scoped Classical in
def wave (f : J → E → ℂ) : F J L →L[ℂ] F J L :=
  if hf : Bounded f then
    Weighted.op (back k) (a := sample θ h k f) hf.bound.choose_spec.1
      (fun i => hf.bound.choose_spec.2 i.1 _)
  else 0

theorem wave_coeff (hf : Bounded f) (v : F J L) (j : J) (m : L) :
    wave θ h k f v (j,m) = f j (mid θ h k j (m-k)) * v (j,m-k) := by
  rw [wave,dite_eq_left hf]
  rfl

theorem wave_norm_le {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B) :
    ‖wave θ h k f‖ ≤ B := by
  have hf : Bounded f := ⟨B,hb⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  have he : wave θ h k f v = Weighted.act (back k) (a := sample θ h k f)
      (B := B) (fun i => hb i.1 _) v := by
    apply lp.ext
    exact funext fun ⟨j,n⟩ => wave_coeff θ h k hf v j n
  rw [he]
  exact Weighted.act_bound _ hB _ _

theorem wave_apply (hf : Bounded f) (j : J) (n : L) :
    wave θ h k f (e j n) = f j (mid θ h k j n) • e j (n+k) := by
  classical
  apply lp.ext
  funext ⟨i,m⟩
  rw [wave_coeff θ h k hf,lp.coeFn_smul,Pi.smul_apply,e_apply,e_apply]
  by_cases hm : (i,m) = (j,n+k)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm
    simp
  · have hn : (i,m-k) ≠ (j,n) := by
      intro he
      apply hm
      exact Prod.ext (Prod.mk.inj he).1 (sub_eq_iff_eq_add.mp (Prod.mk.inj he).2)
    simp only [ite_eq_right hm,ite_eq_right hn,mul_zero,smul_zero]

end BerryTabor.Toroidal
