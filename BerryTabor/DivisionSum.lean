module

public import BerryTabor.DivisionWindows

@[expose] public section


/-! # Exact finite superposition of sheared columns -/
noncomputable section
namespace BerryTabor.Canonical.Window.Column
open Stationary Set Filter Topology MeasureTheory
open scoped ContDiff

variable {d n : ℕ} {t : ℝ} {q p : E d × E d → E d} {r : E d × E d}
    {G : Patch q p r t} {W : Window G}

def nullColumn (W : Window G) : W.Column where
  a _ := 0
  smooth := contDiff_const
  compact := by simp [HasCompactSupport]
  inside := by simp

theorem nullVector (W : Window G) (h : ℝ) (I : E d) :
    (nullColumn W).normalizedVector h I = 0 := by
  apply Lp.ext
  filter_upwards [(nullColumn W).eval_ae h I,Lp.coeFn_zero ℂ 2 volume] with x hx hz
  rw [hx,hz]
  simp [state,Left.wave,nullColumn]

theorem exists_total (u : Fin n → W.Column) (s : Finset (Fin n)) :
    ∃ B : W.Column, (∀ x, B.a x = ∑ i ∈ s, (u i).a x) ∧
      ∀ h I, B.normalizedVector h I = ∑ i ∈ s, (u i).normalizedVector h I := by
  induction s using Finset.induction_on with
  | empty => exact ⟨nullColumn W,fun x => by simp [nullColumn],fun h I => by simp [nullVector]⟩
  | @insert j s hj ih =>
    obtain ⟨B,hB,hv⟩ := ih
    have hc : ContDiff ℝ ∞ (fun _ : ℝ × E d => (-1:ℂ)) := contDiff_const
    refine ⟨(u j).subtract B hc,fun x => ?_,fun h I => ?_⟩
    · simp [subtract,Finset.sum_insert hj,hB]
    · simp [subtract_vector,Finset.sum_insert hj,hv]

def total (u : Fin n → W.Column) := (exists_total u Finset.univ).choose

theorem total_apply (u : Fin n → W.Column) (p : Input d) :
    (total u).a p = ∑ i, (u i).a p := (exists_total u Finset.univ).choose_spec.1 p

theorem total_vector (u : Fin n → W.Column) (h : ℝ) (I : E d) :
    (total u).normalizedVector h I = ∑ i, (u i).normalizedVector h I :=
  (exists_total u Finset.univ).choose_spec.2 h I

end BerryTabor.Canonical.Window.Column
