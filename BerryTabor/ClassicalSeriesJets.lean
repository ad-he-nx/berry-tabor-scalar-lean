module

public import BerryTabor.ScalarAsymptotic

@[expose] public section


/-!
# Differential rules of unbounded jet order and finite truncation
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Topology Set Filter Function MeasureTheory Stationary IntegralActions Toroidal
open Transport Toroidal.FourierLocal Manifold
open scoped ContDiff
variable {d n k N : ℕ} {r : ℝ}
    {a b : ℝ → PhasePoint d → ℂ}
variable {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
    {f : X → ℝ} {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

/-- The order of the physical jet can depend on the coefficient.
Index `j` prescribes the coefficient multiplying `h^(j+1)`. -/
structure ClassicalRule (P : CotangentAtlas m d X I) where
  k : ℕ → ℕ
  lower : I → (j : ℕ) → Slots d (k j) → ℂ
  smooth : ∀ i j, ContDiffOn ℝ ∞ (lower i j) {p | p.1.1 ∈ (P.chart i).e.target}

namespace ClassicalRule
variable (C : ClassicalRule P)

def raw (i : I) (f : X → ℝ) (j : ℕ) (w : PhasePoint d) : ℂ :=
  C.lower i j (w,Division.Field.field (C.k j) (f ∘ P.physical i) w)

/-- Retain all derivatives through order `n`, including the value. -/
def restrictJet (h : n ≤ k) (p : Slots d k) : Slots d n :=
  (p.1,fun i => p.2 ⟨i.val,lt_of_lt_of_le i.isLt (Nat.succ_le_succ h)⟩)

theorem restrictJet_smooth (h : n ≤ k) : ContDiff ℝ ∞ (restrictJet (d := d) h) := by
  unfold restrictJet
  apply contDiff_fst.prodMk
  apply contDiff_pi.mpr
  intro i
  let j : Fin (k+1) := ⟨i.val,lt_of_lt_of_le i.isLt (Nat.succ_le_succ h)⟩
  exact (ContinuousLinearMap.proj j : Division.Field.Data (PhasePoint d) k →L[ℝ]
    (PhasePoint d [×j.val]→L[ℝ] ℝ)).contDiff.comp contDiff_snd

def jetOrder (N : ℕ) := Finset.univ.sup (fun j : Fin N => C.k j.val)

theorem le_jetOrder (j : Fin N) : C.k j.val ≤ C.jetOrder N :=
  Finset.le_sup (f := fun i : Fin N => C.k i.val) (Finset.mem_univ j)

def finiteRule (N : ℕ) : Coefficients P (C.jetOrder N) N where
  lower i j := C.lower i j.val ∘ restrictJet (C.le_jetOrder j)
  smooth i j := (C.smooth i j.val).comp (restrictJet_smooth (C.le_jetOrder j)).contDiffOn
    (fun _ hx => hx)

theorem finiteRule_raw (i : I) (f : X → ℝ) (j : Fin N) :
    (C.finiteRule N).raw i f j = C.raw i f j.val := rfl

def maxOrder := C.jetOrder (9*d+8)

/-- The finite initial segment needed for the scalar point-process theorem. -/
def truncate : Coefficients P C.maxOrder (9*d+8) := C.finiteRule (9*d+8)

theorem truncate_raw (i : I) (f : X → ℝ) (j : Fin (9*d+8)) :
    C.truncate.raw i f j = C.raw i f j.val := rfl

end ClassicalRule

end BerryTabor.Canonical.Unity
