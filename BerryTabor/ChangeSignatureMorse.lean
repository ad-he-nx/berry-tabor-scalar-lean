module

public import BerryTabor.ChangeSignatureWitt
public import BerryTabor.PhaseBridgeAmplitude
public import BerryTabor.MaslovFresnel

@[expose] public section


/-! # The signature calculated in a local Morse chart -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open QuadraticMap Module Set Stationary
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def diagonal (B : V →L[ℝ] V →L[ℝ] ℝ) : QuadraticForm ℝ V :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℝ
    (fun x y : V => B x y)
    (by intros; rw [map_add,add_apply])
    (by intros; rw [map_smul,smul_apply])
    (by intros; rw [map_add]) (by intros; rw [map_smul]))

theorem diagonal_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (x : V) : diagonal B x = B x x := rfl

variable {m : ℕ} {g : E m → ℝ}

theorem diagonal_chart (c : Morse.Chart g) (hg : ContDiff ℝ ∞ g)
    (hz : fderiv ℝ g 0 = 0) (e : E m ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (h : ∀ x w, fderiv ℝ (fderiv ℝ g) 0 x w = 2 * B (e x) (e w)) :
    Equivalent (weightedSumSquares ℝ c.q) (diagonal B) := by
  let L := LinearMap.equivOfDetNeZero (fderiv ℝ c.e 0).toLinearMap (c.det_ne_zero c.center)
  let r := EuclideanSpace.equiv (Fin m) ℝ
  let D := (r.symm.toLinearEquiv.trans L).trans e.toLinearEquiv
  refine ⟨⟨D,fun x => ?_⟩⟩
  have hu := PhaseBridge.second_in_chart c hg hz (r.symm x) (r.symm x)
  rw [PhaseBridge.form_second, h, ← PhaseBridge.form_inner] at hu
  have hz' := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hu
  simp only [weightedSumSquares_apply,smul_eq_mul,← _root_.sq]
  exact hz'.symm

theorem chart_index [FiniteDimensional ℝ V] (c : Morse.Chart g) (hg : ContDiff ℝ ∞ g)
    (hz : fderiv ℝ g 0 = 0) (e : E m ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (h : ∀ x w, fderiv ℝ (fderiv ℝ g) 0 x w = 2 * B (e x) (e w)) :
    sigPos (diagonal B) + sigNeg (diagonal B) = finrank ℝ V ∧
    ∑ i, c.q i = index (diagonal B) := by
  have he := diagonal_chart c hg hz e B h
  have hd : finrank ℝ V = m := by rw [← e.toLinearEquiv.finrank_eq]; simp [E]
  have hc : {i | c.q i < 0} = {i | 0 < c.q i}ᶜ := by
    ext i
    rcases c.signs i with hi|hi <;> norm_num [hi]
  have hn : sigPos (diagonal B) + sigNeg (diagonal B) = m := by
    rw [← he.sigPos_eq,← he.sigNeg_eq,QuadraticForm.sigPos_weightedSumSquares,
      QuadraticForm.sigNeg_weightedSumSquares,hc,Set.ncard_add_ncard_compl,Nat.card_fin]
  refine ⟨hn.trans hd.symm,?_⟩
  have hi (i : Fin m) : Maslov.inertia (c.q i) = c.q i := by
    rcases c.signs i with hi|hi <;> norm_num [Maslov.inertia,hi]
  have hh := Maslov.inertia_count c.q
  simp only [hi,Fintype.card_fin,← QuadraticForm.sigPos_weightedSumSquares,
    he.sigPos_eq] at hh
  have he' : (sigPos (diagonal B) : ℝ) + sigNeg (diagonal B) = m := by exact_mod_cast hn
  unfold index
  linarith

end BerryTabor.Canonical.Transport.Inertia
