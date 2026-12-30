module

public import BerryTabor.BatchBorel

@[expose] public section


/-! # The joint event depends only on the closed cubes -/
noncomputable section
namespace BerryTabor.Batch
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core partial₀ partial_along along along_mem)
open Rare.Box.UnitGrid (profile spectrum point mem_all)

variable {m d n : ℕ}

lemma partial_eq {f g : Point (n+1) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (he : EqOn f g (core 0 1)) {x : Point (n+1)}
    (hx : x ∈ core 0 1) : partial₀ f x = partial₀ g x := by
  let I := Icc (0:ℝ) (0+1)
  have he' : EqOn (f ∘ along x) (g ∘ along x) I :=
    fun _ hu => he (along_mem hx hu)
  have hm : x 0 ∈ I := ⟨hx.1 0,hx.2 0⟩
  have hu : UniqueDiffWithinAt ℝ I (x 0) := uniqueDiffOn_Icc (by norm_num) _ hm
  exact hu.eq_deriv _ (partial_along x (hf.differentiable (by simp) _)).hasDerivWithinAt
    ((partial_along x (hg.differentiable (by simp) _)).hasDerivWithinAt.congr_of_mem
      (fun _ hx => he' hx) hm)

lemma spectrum_eq {f g : Point d → ℝ} (he : EqOn f g (core 0 1)) (h : ℝ) (u : Shift d) :
    spectrum f h u = spectrum g h u := by
  let I := ↥(Rare.Box.UnitGrid.all h u)
  have hh : (fun i : I => f (point h u i.val)) = fun i : I => g (point h u i.val) :=
    funext fun i => he (mem_all.mp i.property)
  exact congrArg (fun l => Spectrum.mk I inferInstance l) hh


lemma grid_eq {F G : Fin m → Point d → ℝ} (he : ∀ k, EqOn (F k) (G k) (core 0 1))
    (h : ℝ) (u : Shift (m*d)) : grid F h u = grid G h u := by
  let I := Σ k : Fin m, ↥(Rare.Box.UnitGrid.all h (shift u k))
  let lev (T : Fin m → Point d → ℝ) (i : I) := T i.1 (point h (shift u i.1) i.2.val)
  have hh : lev F = lev G := funext fun i => he i.1 (mem_all.mp i.2.property)
  exact congrArg (fun l => Spectrum.mk I inferInstance l) hh

theorem Simultaneous.congr {F G : Fin m → Point (n+2) → ℝ}
    (h : Simultaneous F) (hf : ∀ k, ContDiff ℝ ∞ (F k)) (hg : ∀ k, ContDiff ℝ ∞ (G k))
    (he : ∀ k, EqOn (F k) (G k) (core 0 1)) : Simultaneous G := by
  have hp : (fun k => profile (F k)) = fun k => profile (G k) := by
    funext k
    unfold profile
    exact congrArg Matching.projectionProfile (Measure.map_congr
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hx => he k hx))
  intro hi s
  have hs : ∀ k, Cube.Increasing (F k) := by
    intro k x hx
    rw [partial_eq (hf k) (hg k) (he k) hx]
    exact hi k x hx
  have ht := h hs s
  simp_rw [grid_eq he,hp] at ht
  exact ht

end BerryTabor.Batch

