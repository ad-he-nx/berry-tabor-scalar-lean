module

public import BerryTabor.RareRapidPatch
public import BerryTabor.ConcentrationHarmonicLaw

@[expose] public section


/-!
# Compact classical symbols for actual smooth angular data

The input lower coefficients are real smooth functions of the angle,
the action and finitely many derivatives of the Hamiltonian. Both the
principal and all the lower coefficients are compactified in the action
variable. Their Fourier series have the required rapid decay. Their
germs, including those of the principal term, agree with the prescribed
rules wherever the mask is one.
-/

open Filter Set Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.Angular

open Symbol IntegralActions RapidModes
open Rare.Box (Point Label)

variable {d k : ℕ} {S : Set (Space d)} {H : Space d → ℝ}

structure Collar (S : Set (Space d)) (H : Space d → ℝ) where
  χ : Space d → ℝ
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  near : ∀ x ∈ S, χ =ᶠ[𝓝 x] 1
  definedOn : ∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ H x

namespace Collar

variable (C : Collar S H) (p : Prescription d k)

theorem exists_on {D : Set (Space d)} (hS : IsCompact S) (hD : IsOpen D) (hs : S ⊆ D)
    (hh : ContDiffOn ℝ ∞ H D) : Nonempty (Collar S H) := by
  obtain ⟨χ,hχ,hc,hin,hn⟩ := smooth_smaller hS (U := D)
    (fun _ hx => hD.mem_nhds (hs hx))
  exact ⟨χ,hχ,hc,hn,fun _ hx => hh.contDiffAt (hD.mem_nhds (hin hx))⟩

def main : Space d → ℝ := C.χ * H

theorem main_smooth : ContDiff ℝ ∞ C.main := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport C.χ
  · exact C.smooth.contDiffAt.mul (C.definedOn x hx)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change C.χ y = 0 at hy
    simp [main,hy]

theorem main_compact : HasCompactSupport C.main := C.compact.mul_right

theorem main_germ {x} (hx : x ∈ S) : C.main =ᶠ[𝓝 x] H := by
  filter_upwards [C.near x hx] with y hy
  change C.χ y = 1 at hy
  simp [main,hy]

def lowerSymbol (m : ℕ) (x : Space d) (t : Angle d) :=
  C.χ x * p.lowerOrder m (jet k (fun _ => C.main) () x) t

theorem regular (m : ℕ) : Regular (C.lowerSymbol p m) where
  smooth := by
    have hj : ContDiff ℝ ∞ (jet k (fun _ => C.main) ()) :=
      contDiff_id.prodMk (contDiff_pi.mpr fun j =>
        C.main_smooth.iteratedFDeriv_right (by simp))
    exact (C.smooth.comp contDiff_fst).mul
      ((p.smooth m).comp ((hj.comp contDiff_fst).prodMk contDiff_snd))
  compact := ⟨tsupport C.χ,C.compact,fun _ hx _ => by
    simp [lowerSymbol,image_eq_zero_of_notMem_tsupport hx]⟩

def coeffs (i : ℕ) : Modes Unit (Space d) (lattice d) :=
  if i = 0 then Symbol.principal (fun _ => C.main) (lattice d)
    else modes (C.lowerSymbol p i)

theorem rapid (i : ℕ) : RapidModes (C.coeffs p i) := by
  unfold coeffs
  split
  · exact (Nice.principal _ (fun _ => C.main_smooth) (fun _ => C.main_compact)).rapidModes
  exact (C.regular p i).rapid

theorem germ (x : Space d) (hx : x ∈ S) (i : ℕ) (hi : i < order d) :
    RapidModes.AgreeAt () () x (C.coeffs p i)
      ((p.recipe.physical (order d)).val (fun _ => H) i) := by
  unfold RapidModes.AgreeAt
  by_cases h : i = 0
  · subst i
    rw [RapidModes.Formal.physical_first]
    filter_upwards [C.main_germ hx] with y hy
    funext l
    simp [coeffs,Symbol.principal,hy]
  simp only [coeffs,ite_eq_right h,RapidModes.Formal.physical,ite_eq_left hi,
    RapidModes.hermitian_eq (p.hermitian _ _)]
  filter_upwards [C.near x hx,eventually_eventually_nhds.mpr (C.main_germ hx)] with y hy hz
  change C.χ y = 1 at hy
  have he : C.lowerSymbol p i y = p.lowerOrder i (jet k (fun _ => H) () y) := by
    funext t
    rw [lowerSymbol,hy,one_mul]
    exact congrArg (fun u => p.lowerOrder i u t) ((jet_local d k).germ
      (H := fun _ => C.main) (H' := fun _ => H) (j := ()) hz)
  funext l
  rw [modes_apply,he]
  rfl

end Collar
end BerryTabor.Toroidal.Angular
