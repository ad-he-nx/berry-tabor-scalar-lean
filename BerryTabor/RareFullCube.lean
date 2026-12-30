module

public import BerryTabor.RareDomain

@[expose] public section


/-!
# One full action cube and its retained subcubes

The longitudinal derivatives of the continuous proposed and reference
maps imply the sliced comparison. The removed volume is the ordinary
Lebesgue measure of the part not covered by retained cells.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare.Box

variable {n : ℕ} {c : Constants} {h : ℝ} {T : Tiling n c h} {s : SliceBounds}
    {r : Profile} {δ η d : ℝ}

/-- The coordinate hypotheses on a full cube. The proposed map is allowed
to depend on all coefficients, and must be local on retained cells. -/
structure FullCube (T : Tiling n c h) (s : SliceBounds) (r : Profile) (δ η d : ℝ) where
  a : Point (n+2)
  side : ℝ
  reference : Point (n+2) → ℝ
  proposed : Point (n+2) → T.Draws → ℝ
  measurable : Measurable reference
  target : (volume.restrict (core a side)).map reference = projected r.r
  B : Longitudinal proposed a side s.m
  F : Longitudinal (fun x (_ : T.Draws) => reference x) a side s.m
  width : side^(n+1) ≤ s.V
  change : ∀ x ∈ core a side, ∀ v, |proposed x v - reference x| ≤ δ
  derivative : ∀ x ∈ core a side, ∀ v, |B.J x v - F.J x v| ≤ η
  regular : ∀ x ∈ core a side, ∀ y ∈ core a side, ∀ v,
    |B.J x v - B.J y v| ≤ s.L * s.m * ‖x-y‖
  on_cells : T.Local proposed
  disjoint : Pairwise (Function.onFun Disjoint T.region)
  subset : T.union ⊆ core a side
  missing : volume.real (core a side \ T.union) ≤ d

namespace FullCube

variable (G : FullCube T s r δ η d)

def removed := ((volume.restrict (core G.a G.side \ T.union)).prod T.law).map
  (Function.uncurry G.proposed)

instance finite_removed : IsFiniteMeasure G.removed := by
  constructor
  unfold removed
  rw [Measure.map_apply G.B.measurable MeasurableSet.univ, preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ,mul_one]
  exact (measure_mono sdiff_subset).trans_lt (core_finite _ _)

lemma domain :
    (((transverse T.law G.a G.side).prod volume).restrict
      {p : (Point (n+1) × T.Draws) × ℝ | p.2 ∈ Icc (G.a 0) (G.a 0+G.side)}).map
      (fun p => (G.B.branch p.1).f p.2) = T.field.kept + G.removed :=
  (G.B.map T.law).trans
    (G.on_cells.domain G.B.measurable G.disjoint measurableSet_Icc G.subset)

lemma reference_map :
    (((transverse T.law G.a G.side).prod volume).restrict
      {p : (Point (n+1) × T.Draws) × ℝ | p.2 ∈ Icc (G.a 0) (G.a 0+G.side)}).map
      (fun p => (G.F.branch p.1).f p.2) = projected r.r := by
  rw [G.F.map T.law]
  change ((volume.restrict (core G.a G.side)).prod T.law).map (G.reference ∘ Prod.fst) = _
  rw [← Measure.map_map G.measurable measurable_fst, Measure.map_fst_prod,measure_univ,
    one_smul,G.target]

lemma slice_mem (z : Point (n+1) × T.Draws) {u : ℝ} (hu : u ∈ Icc (G.a 0) (G.a 0+G.side)) :
    assemble u (Longitudinal.clamp G.a G.side z.1) ∈ core G.a G.side :=
  (assemble_core _ _ _ _).mpr ⟨hu, Longitudinal.clamp_mem G.B.side _⟩

lemma slice_regular (z : Point (n+1) × T.Draws) : (G.B.branch z).Regular s.L := by
  intro u hu t ht
  have he : ‖assemble u (Longitudinal.clamp G.a G.side z.1) -
      assemble t (Longitudinal.clamp G.a G.side z.1)‖ ≤ |u-t| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k => ?_
    cases k using Fin.cases
    · simp [assemble,Real.norm_eq_abs]
    · simp [assemble]
  exact (G.regular _ (G.slice_mem z hu) _ (G.slice_mem z ht) z.2).trans
    (mul_le_mul_of_nonneg_left he (mul_nonneg s.L_nonneg s.m_pos.le))

def rectangle : Rectangle T.field.kept r s.m s.L δ η s.V d where
  Z := Point (n+1) × T.Draws
  μ := transverse T.law G.a G.side
  a _ := G.a 0
  b _ := G.a 0+G.side
  left := measurable_const
  right := measurable_const
  B := G.B.slices
  F := G.F.slices
  map := G.B.branch_measurable
  reference := G.F.branch_measurable
  target := G.reference_map
  removed := G.removed
  domain := G.domain
  volume_bound := (image_volume volume T.law _ G.B.measurable).trans_le G.missing
  width := (transverse_size T.law G.a G.B.side).trans_le G.width
  change := ae_of_all _ fun z _ hu => G.change _ (G.slice_mem z hu) z.2
  derivative := ae_of_all _ fun z _ hu => G.derivative _ (G.slice_mem z hu) z.2
  regular := ae_of_all _ G.slice_regular

end FullCube
end BerryTabor.Rare.Box
