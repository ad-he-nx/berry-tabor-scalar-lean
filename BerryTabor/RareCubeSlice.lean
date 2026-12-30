module

public import BerryTabor.RareAxis

@[expose] public section


/-!
# The one-cube density bound from a longitudinal derivative

Restricting a cube to any measurable subset can only decrease the
pushforward measure. In particular, clipping and discarding boundary
slivers preserve the upper bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

namespace BerryTabor.Rare.Box

variable {d : ℕ} {a : Point (d+1)} {r m : ℝ} {U : Type} [MeasurableSpace U]

/-- Jointly measurable longitudinal derivative, bounded away from zero
on the cube for all coefficients. -/
structure Longitudinal (f : Point (d+1) → U → ℝ) (a : Point (d+1)) (r m : ℝ) where
  J : Point (d+1) → U → ℝ
  pos : 0 < m
  side : 0 ≤ r
  measurable : Measurable (Function.uncurry f)
  jacobian : Measurable (Function.uncurry J)
  derivative : ∀ x ∈ core a r, ∀ v, HasDerivAt (fun t => f (along x t) v) (J x v) (x 0)
  lower : ∀ x ∈ core a r, ∀ v, m ≤ J x v

namespace Longitudinal

variable {f : Point (d+1) → U → ℝ} (B : Longitudinal f a r m)

def clamp (a : Point (d+1)) (r : ℝ) (y : Point d) :=
  if y ∈ core (tail a) r then y else tail a

lemma clamp_measurable : Measurable (clamp a r) :=
  measurable_id.ite (show MeasurableSet {y | y ∈ core (tail a) r} from measurableSet_Icc) measurable_const

lemma clamp_mem (hr : 0 ≤ r) (y : Point d) : clamp a r y ∈ core (tail a) r := by
  unfold clamp
  split
  · assumption
  · exact left_mem_Icc.mpr fun _ => le_add_of_nonneg_right hr

def branch (z : Point d × U) : Branch (a 0) (a 0+r) m where
  f t := f (assemble t (clamp a r z.1)) z.2
  J t := B.J (assemble t (clamp a r z.1)) z.2
  endpoints := le_add_of_nonneg_right B.side
  pos := B.pos
  derivative _ ht :=
    B.derivative _ ((assemble_core _ _ _ _).mpr ⟨ht,clamp_mem B.side z.1⟩) z.2
  lower _ ht := B.lower _ ((assemble_core _ _ _ _).mpr ⟨ht,clamp_mem B.side z.1⟩) z.2

lemma assembled_measurable :
    Measurable (fun z : (Point d × U) × ℝ => (assemble z.2 (clamp a r z.1.1),z.1.2)) :=
  (assemble_volume.measurable.comp
    (measurable_snd.prodMk ((clamp_measurable (a := a) (r := r)).comp (measurable_fst.comp measurable_fst)))).prodMk
    (measurable_snd.comp measurable_fst)

lemma branch_measurable :
    Measurable (fun p : (Point d × U) × ℝ => (B.branch p.1).f p.2) :=
  B.measurable.comp (assembled_measurable (a := a) (r := r))

def slices : Slices (fun _ : Point d × U => a 0) (fun _ => a 0+r) m :=
  Branch.slices B.branch measurable_const measurable_const B.branch_measurable
    (B.jacobian.comp (assembled_measurable (a := a) (r := r)))

variable (P : Measure U) [IsProbabilityMeasure P]

lemma clamp_ae :
    ∀ᵐ p ∂(transverse P a r).prod (volume : Measure ℝ), clamp a r p.1.1 = p.1.1 := by
  have he : ∀ᵐ y ∂volume.restrict (core (tail a) r), clamp a r y = y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact ite_eq_left hy
  exact Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae he)

theorem map :
    (((transverse P a r).prod volume).restrict
      {p : (Point d × U) × ℝ | p.2 ∈ Icc (a 0) (a 0+r)}).map
      (fun p => (B.branch p.1).f p.2) =
      ((volume.restrict (core a r)).prod P).map (Function.uncurry f) := by
  rw [← (action_preserving P a r).map_eq,
    Measure.map_map B.measurable (action_preserving P a r).measurable]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_of_ae (clamp_ae (a := a) (r := r) P)] with p hp
  change f (assemble p.2 (clamp a r p.1.1)) p.1.2 = f (assemble p.2 p.1.1) p.1.2
  rw [hp]

def cubeSlice {s : Set (Point (d+1))} {R : ℝ} (hs : s ⊆ core a r) (hr : r ≤ R) :
    Model.SiteField.CubeSlice
      (((volume.restrict s).prod P).map (Function.uncurry f)) (1 / m * R^d) where
  Y := Point d × U
  ν := transverse P a r
  a _ := a 0
  b _ := a 0+r
  m := m
  F := B.slices
  width := by
    rw [transverse_size P a B.side,mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ B.side hr _)
      (div_nonneg zero_le_one B.pos.le)
  left := measurable_const
  right := measurable_const
  map := B.branch_measurable
  domain := (Measure.map_mono (Measure.prod_mono (Measure.restrict_mono hs le_rfl) le_rfl)
    B.measurable).trans_eq (B.map P).symm

end Longitudinal

namespace Tiling

variable {n : ℕ} {c : Constants} {h : ℝ} (T : Tiling n c h)

/-- The only one-cube hypothesis in this theorem is a derivative bound
on the proposed level as a function of one action coordinate. -/
theorem cubes (q : T.Q)
    (H : Longitudinal ((T.B q).level h) (T.P.data q).x (T.P.side q) m) :
    Nonempty (Model.SiteField.CubeSlice (T.field.image q) (1 / m * Scale.width c.β h^(n+1))) :=
  ⟨H.cubeSlice (Probe.vectorLaw _) (T.P.data q).region_subset (T.P.small q)⟩

end Tiling
end BerryTabor.Rare.Box
