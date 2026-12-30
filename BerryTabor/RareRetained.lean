module

public import BerryTabor.RareProjectionGap

@[expose] public section


/-!
# Image measure of the retained cells

The same image measure can be calculated by exposing the scalar coefficient
at each action site or by slicing action space for fixed coefficients.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare.Model.SiteField

variable {M : Model} {h A C W D R : ℝ} (X : M.SiteField h A C W D R)

def retained (q : M.Q) := X.μ.restrict (⋃ i ∈ M.active q, X.cell q i)

instance finite_retained (q : M.Q) : IsFiniteMeasure (X.retained q) := by
  constructor
  unfold retained
  rw [Measure.restrict_apply_univ, measure_biUnion_finset (X.disjoint q) (X.measurable q)]
  exact ENNReal.sum_lt_top.mpr (X.finite q)

def image (q : M.Q) := ((X.retained q).prod (M.law q)).map (Function.uncurry (X.x q))

def kept := ∑ q, X.image q

def Joint : Prop := ∀ q, Measurable (Function.uncurry (X.x q))

def field (hx : X.Joint) (q : M.Q) :
    Field (M.law q) (X.x q) (C / (A/2)) ((W + C * D) / (A/2)^2) where
  ρ z := (X.site q z).mix.mean
  measurable := hx q
  mg := X.density_measurable q
  bounded z := (X.site q z).bound
  marginal z := (X.site q z).marginal (hx q).of_uncurry_left

variable {hRh : 0 ≤ R*h}

theorem cube_continuous (hx : X.Joint) (q : M.Q) : Continuous ((X.cells hRh).cube q) := by
  have hC := X.w.C_nonneg
  have hW := X.w.W_nonneg
  by_cases he : Nonempty X.Z
  · obtain ⟨z⟩ := he
    have hD := (X.site q z).D_nonneg
    exact (X.field hx q).continuous (X.retained q) (by positivity)
  · let : IsEmpty X.Z := not_nonempty_iff.mp he
    change Continuous ((X.field hx q).density (X.retained q))
    have hz : (X.field hx q).density (X.retained q) = fun _ => 0 := by
      funext e
      have hm : X.retained q = 0 := by
        ext s
        rw [Set.eq_empty_of_isEmpty s]
        simp
      simp [Field.density,hm]
    rw [hz]
    exact continuous_const

theorem cube_nonneg (q : M.Q) (e : ℝ) : 0 ≤ (X.cells hRh).cube q e :=
  integral_nonneg (fun z => (X.site q z).mix.nonneg e)

theorem cube_image (hx : X.Joint) (q : M.Q) :
    projected ((X.cells hRh).cube q) = X.image q :=
  ((X.field hx q).pushforward (X.retained q)).symm

theorem total_continuous (hx : X.Joint) : Continuous (X.cells hRh).total :=
  continuous_finsetSum _ fun q _ => X.cube_continuous hx q

theorem total_nonneg (e : ℝ) : 0 ≤ (X.cells hRh).total e :=
  Finset.sum_nonneg fun q _ => X.cube_nonneg q e

theorem total_image (hx : X.Joint) :
    projected (X.cells hRh).total = X.kept := by
  unfold Cells.total kept
  rw [projected_sum _ X.cube_nonneg (fun q => (X.cube_continuous hx q).measurable)]
  exact Finset.sum_congr rfl fun q _ => X.cube_image hx q

/-- A slicing description of one cube, with no density comparison
hypothesis. The projected measures are compared before choosing versions. -/
structure CubeSlice (σ : Measure ℝ) (S : ℝ) where
  Y : Type
  [mY : MeasurableSpace Y]
  ν : Measure Y
  [finite : IsFiniteMeasure ν]
  a : Y → ℝ
  b : Y → ℝ
  m : ℝ
  F : Slices a b m
  width : ν.real univ * (1/m) ≤ S
  left : Measurable a
  right : Measurable b
  map : Measurable (fun p : Y × ℝ => (F.branch p.1).f p.2)
  domain : σ ≤ ((ν.prod volume).restrict {p : Y × ℝ | p.2 ∈ Icc (a p.1) (b p.1)}).map
    (fun p => (F.branch p.1).f p.2)

attribute [instance] CubeSlice.mY CubeSlice.finite

lemma cube_bound (hx : X.Joint) {S : ℝ} (q : M.Q) (P : CubeSlice (X.image q) S) (e : ℝ) :
    (X.cells hRh).cube q e ≤ S := by
  have he := P.domain
  rw [P.F.pushforward P.ν P.left P.right P.map] at he
  refine continuous_le_of_projected_le (X.cube_continuous hx q) (P.F.nonneg P.ν) ?_
    (fun t => (P.F.density_bound P.ν t).trans P.width) e
  rw [X.cube_image hx]
  exact he

end BerryTabor.Rare.Model.SiteField
