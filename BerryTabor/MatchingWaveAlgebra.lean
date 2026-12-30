module

public import BerryTabor.MatchingWaveSingle

@[expose] public section


/-!
# Exact algebra of single toroidal Weyl modes

The shift in the Weyl product is determined by the two midpoint
identities. Reversing the mode leaves the midpoint unchanged.
-/

noncomputable section

namespace BerryTabor.Toroidal

open scoped ComplexConjugate

variable {J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Submodule ℤ E}
    (θ : ℝ → J → E) (h : ℝ) (k l : L) {f g : J → E → ℂ}

theorem mid_right (j : J) (n : L) :
    mid θ h (k+l) j n - (h/2) • (k:E) = mid θ h l j n := by
  simp only [mid,Submodule.coe_add]
  module

theorem mid_left (j : J) (n : L) :
    mid θ h (k+l) j n + (h/2) • (l:E) = mid θ h k j (n+l) := by
  simp only [mid,Submodule.coe_add]
  module

theorem mid_neg (j : J) (n : L) :
    mid θ h (-k) j (n+k) = mid θ h k j n := by
  simp only [mid,Submodule.coe_add,Submodule.coe_neg]
  module

theorem wave_zero : wave θ h k (fun _ _ => 0) = 0 := by
  apply ext_basis
  intro j n
  rw [wave_apply θ h k (f := fun _ _ => 0) ⟨0,fun _ _ => le_of_eq norm_zero⟩,zero_smul]
  rfl

theorem wave_add (hf : Bounded f) (hg : Bounded g) :
    wave θ h k (fun j x => f j x + g j x) = wave θ h k f + wave θ h k g := by
  apply ext_basis
  intro j n
  rw [add_apply,wave_apply θ h k (hf.add hg),wave_apply θ h k hf,
    wave_apply θ h k hg,add_smul]

theorem wave_smul (a : ℂ) (hf : Bounded f) :
    wave θ h k (fun j x => a * f j x) = a • wave θ h k f := by
  apply ext_basis
  intro j n
  rw [smul_apply,wave_apply θ h k (hf.smul a),
    wave_apply θ h k hf,mul_smul]

theorem wave_mul (hf : Bounded f) (hg : Bounded g) :
    wave θ h k f * wave θ h l g = wave θ h (k+l)
      (fun j x => f j (x+(h/2) • (l:E)) * g j (x-(h/2) • (k:E))) := by
  apply ext_basis
  intro j n
  change wave θ h k f (wave θ h l g (e j n)) = _
  rw [wave_apply θ h l hg,map_smul,wave_apply θ h k hf,
    wave_apply θ h (k+l) (hf.product hg ((h/2) • (l:E)) ((h/2) • (k:E))),
    mid_left,mid_right,add_assoc,add_comm l k,mul_comm,mul_smul]

theorem wave_star (hf : Bounded f) :
    star (wave θ h k f) = wave θ h (-k) (fun j x => conj (f j x)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext ⟨j,n⟩
  rw [← inner_e]
  change inner ℂ _ (ContinuousLinearMap.adjoint (wave θ h k f) v) = _
  rw [ContinuousLinearMap.adjoint_inner_right,wave_apply θ h k hf,inner_smul_left,inner_e,
    wave_coeff θ h (-k) hf.conj,sub_neg_eq_add,mid_neg]

end BerryTabor.Toroidal
