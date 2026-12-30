module

public import BerryTabor.RarePrincipalBlock

@[expose] public section


/-!
# Canonical reference profile of a smooth principal symbol

The profile is the actual pushforward density of Lebesgue measure on
the unit action cube. Its version is fixed by longitudinal slicing.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace BerryTabor.Rare.Box.Principal

variable {n : ℕ} {Z : Type} [TopologicalSpace Z] (G : Principal (n+1) Z)

def longitudinal {U : Type} [MeasurableSpace U] [TopologicalSpace U] [BorelSpace U]
    [SecondCountableTopology U] {φ : U → Z} (hφ : Continuous φ) :
    Longitudinal (fun x v => G.F (φ v) x) 0 1 G.m where
  J x v := partial₀ (G.F (φ v)) x
  pos := G.m_pos
  side := zero_le_one
  measurable := (G.continuous.comp ((hφ.comp continuous_snd).prodMk continuous_fst)).measurable
  jacobian := (G.partial_cont.comp ((hφ.comp continuous_snd).prodMk continuous_fst)).measurable
  derivative x _ v := partial_along x ((G.smooth (φ v)).differentiable (by simp) _)
  lower x hx v := G.lower (φ v) x hx

def reference (z : Z) := G.longitudinal (φ := fun _ : Unit => z) continuous_const

def referenceMeasure (n : ℕ) := transverse (Measure.dirac ()) (0 : Point (n+1)) 1

instance (n : ℕ) : IsFiniteMeasure (referenceMeasure n) := by
  unfold referenceMeasure
  infer_instance

def profile (z : Z) : Profile where
  r := (G.reference z).slices.density (referenceMeasure n)
  measurable := (G.reference z).slices.measurable_density _
  nonneg := (G.reference z).slices.nonneg _
  bounded := ⟨_,(G.reference z).slices.density_bound _⟩

lemma profile_bound (z : Z) (e : ℝ) : (G.profile z).r e ≤ 1 / G.m := by
  refine ((G.reference z).slices.density_bound (referenceMeasure n) e).trans_eq ?_
  unfold referenceMeasure
  rw [transverse_size _ _ zero_le_one, one_pow,one_mul]

theorem target (z : Z) :
    (volume.restrict (core 0 1)).map (G.F z) = projected (G.profile z).r := by
  let R := G.reference z
  have he := R.slices.pushforward (referenceMeasure n) measurable_const measurable_const
    R.branch_measurable
  have hm := R.map (Measure.dirac ())
  change _ = volume.withDensity (fun e => ENNReal.ofReal
    (R.slices.density (referenceMeasure n) e))
  rw [← he]
  refine Eq.trans ?_ hm.symm
  change _ = ((volume.restrict (core 0 1)).prod (Measure.dirac ())).map (G.F z ∘ Prod.fst)
  rw [← Measure.map_map (G.smooth z).continuous.measurable measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

end BerryTabor.Rare.Box.Principal
