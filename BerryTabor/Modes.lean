module

public import BerryTabor.RareWave
public import BerryTabor.Column

@[expose] public section


/-! # Smooth symbols with finitely many angular Fourier modes -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Set

variable {E J Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mode (a : Modes J E Λ) (k : Λ) (j : J) (x : E) := a j x k

structure Nice (a : Modes J E Λ) : Prop where
  good : ∀ k, Good (mode a k)
  finite : ∃ s : Finset Λ, ∀ k ∉ s, mode a k = 0

def Supported (a : Modes J E Λ) (s : Finset Λ) : Prop :=
  ∀ k ∉ s, mode a k = 0

def spike (k : Λ) (f : J → E → ℂ) : Modes J E Λ := by
  classical
  exact fun j x l => if l = k then f j x else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem ext_mode {a b : Modes J E Λ} (h : ∀ k, mode a k = mode b k) : a = b :=
  funext fun j => funext fun x => funext fun k => congrFun (congrFun (h k) j) x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mode_spike [DecidableEq Λ] (k l : Λ) (f : J → E → ℂ) :
    mode (spike k f) l = if l = k then f else 0 := by
  ext j x
  by_cases h : l = k <;> simp [mode,spike,h]

end BerryTabor.Toroidal
