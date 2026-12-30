module

public import BerryTabor.ConcentrationExposure
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section


/-!
# Exposing finitely many coordinates of one infinite product

The background keeps every other coefficient. The product law is not
resampled when the scale changes. In particular all mesh events live on
the same probability space.
-/

open Filter MeasureTheory ProbabilityTheory

noncomputable section

namespace BerryTabor.Probe

variable {ι : Type*} {U : ι → Type*} [m : ∀ i, MeasurableSpace (U i)]
  (law : ∀ i, Measure (U i)) [∀ i, IsProbabilityMeasure (law i)]

private theorem comap_restrict_le (S : Set ι) :
    (MeasurableSpace.pi (X := fun i : S => U i.val)).comap S.domRestrict ≤
      ⨆ i ∈ S, (m i).comap (fun x : ∀ i, U i => x i) := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i => ?_
  rw [MeasurableSpace.comap_comp]
  exact le_iSup_of_le i.val (le_iSup_of_le i.property le_rfl)

/-- Independence of all coordinates in disjoint sets, including an infinite
background. -/
theorem indep_restrictions {S T : Set ι} (h : Disjoint S T) :
    IndepFun (S.domRestrict (π := U)) (T.domRestrict (π := U)) (Measure.infinitePi law) := by
  have hh : iIndepFun (fun i (ω : ∀ i, U i) => ω i) (Measure.infinitePi law) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  rw [iIndepFun_iff_iIndep] at hh
  have hi := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hh h
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le hi (comap_restrict_le S) (comap_restrict_le T)

/-- Split off a finite block and preserve the joint product law. -/
theorem split_preserving (s : Finset ι) :
    MeasurePreserving
      (fun ω : ∀ i, U i => ((s : Set ι)ᶜ.domRestrict ω, s.restrict ω))
      (Measure.infinitePi law)
      ((Measure.infinitePi (fun i : ↥((s : Set ι)ᶜ) => law i.val)).prod
        (Measure.pi (fun i : s => law i.val))) := by
  have hbg : Measurable ((s : Set ι)ᶜ.domRestrict (π := U)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hex : Measurable (s.restrict (π := U)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  refine ⟨hbg.prodMk hex, ?_⟩
  have hi : IndepFun ((s : Set ι)ᶜ.domRestrict (π := U)) (s.restrict (π := U))
      (Measure.infinitePi law) := indep_restrictions law (disjoint_compl_left (a := (s : Set ι)))
  rw [hi.map_prod_eq_prod_map_map hbg.aemeasurable hex.aemeasurable,
    Measure.infinitePi_map_restrict', Measure.infinitePi_map_restrict]


/-- The non-exposed coefficients of a probe draw. -/
abbrev Background {ι : Type*} (U : ι → Type*) (s : Finset ι) :=
  ∀ i : ↥((s : Set ι)ᶜ), U i.val

section Exposure
variable {J : Type} {V : J → Type} [∀ i, MeasurableSpace (V i)]
  (P : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (P i)]
  (s : Finset J) {I : Type} [Fintype I] [DecidableEq I]

/-- Concrete realization of the exposed model on the fixed full draw. The
level of each retained site can see its own cube and the background only. -/
def expose (active : Background V s → s → Finset I)
    (ha : ∀ q i, MeasurableSet {z | i ∈ active z q})
    (level : Background V s → ∀ q : s, I → V q.val → ℝ)
    (hl : ∀ (q : s) i, Measurable (fun z : Background V s × V q.val => level z.1 q i z.2)) :
    Exposure (Measure.infinitePi P) where
  A := Background V s
  bg := Measure.infinitePi fun i : ↥((s : Set J)ᶜ) => P i.val
  Q := s
  U := fun i => V i.val
  law := fun i => P i.val
  split ω := ((s : Set J)ᶜ.domRestrict ω, s.restrict ω)
  preserving := split_preserving P s
  I := I
  active := active
  activeMeas := ha
  level := level
  levelMeas := hl

end Exposure

end BerryTabor.Probe
