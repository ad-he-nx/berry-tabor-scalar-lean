module

public import BerryTabor.TransportBand
public import BerryTabor.TransverseSeries
public import BerryTabor.TransportModeGerms
public import BerryTabor.TransportForward

@[expose] public section


/-!
# Scalar integral tests in place of matrix and frame hypotheses

Each of the three tests permits a different finite list of small
overlap neighbourhoods. Its entry error needs no angular weight.
The coefficients are constructed by the change of phase, normal
form, exact Fresnel flow and angular Fourier transform.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open IntegralActions Polar
open Rare.Box (Label)

variable {d n N : ℕ} {M : Type} [MeasurableSpace M] {m : Measure M}
    {θ : Offset d}
    {A L : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)}

structure IntegralTest (N : ℕ) (θ : Offset d)
    (A L : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)) where
  model : Integral.Model N θ (tested A L)

namespace IntegralTest
variable (T : IntegralTest N θ A L)

def count : ℕ := T.model.decompose.choose

def parts : Fin T.count → Term d := T.model.decompose.choose_spec.choose

theorem error : Decomposition N θ (tested A L) T.parts :=
  T.model.decompose.choose_spec.choose_spec

def symbol : Polar.Series d := truncate N (result T.parts).coefficients

theorem mixed (hA : Limited θ A) (hL : Limited θ L) :
    Polar.Mixed N θ A L T.symbol where
  nice i := by
    rw [symbol,truncate]
    split
    · exact (result T.parts).rapid i
    exact RapidModes.zero
  uniform i := by
    rw [symbol,truncate]
    split
    · exact (result T.parts).uniform i
    exact RapidModes.Uniform.zero
  trunc i hi := by simp [symbol,truncate,not_lt.mpr hi]
  error := by
    obtain ⟨B,hB,hb,he⟩ := T.error.jet.estimate (hA.band hL)
      (fun i _ => (result T.parts).rapid i)
    refine ⟨B,hB,hb,?_⟩
    filter_upwards [he] with h hh z w
    have hu : mixedEntry N θ T.symbol h z w =
        complexEntry N θ (result T.parts).coefficients h z w := by
      unfold mixedEntry complexEntry
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [symbol,truncate,ite_eq_left (Finset.mem_range.mp hi)]
    rw [hu]
    exact hh z w

end IntegralTest
end BerryTabor.Canonical.Transport

namespace BerryTabor.Polar
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Canonical.Transport

variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {g : OpenPrescription O r} {p : OpenPrescription O k}
    {tube : Set (Space d) → Set X}

structure IntegralPatch (B : Canonical.Cross.Partition m J d X)
    (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (S : Set (Space d)) (H : Space d → ℝ)
    {O : Set (Space d)} (g : OpenPrescription O r) (p : OpenPrescription O k)
    (tube : Set (Space d) → Set X) where
  D : Set (Space d)
  opened : IsOpen D
  collar : S ⊆ D
  inside : D ⊆ O
  θ : Offset d
  count : ℕ
  atoms : Fin count → Atom B P D tube
  gram : IntegralTest (forwardOrder d) θ
    (∑ i, (atoms i).first θ) (∑ i, (atoms i).first θ)
  energy : IntegralTest (forwardOrder d) θ
    (∑ i, (atoms i).first θ) (∑ i, (atoms i).second θ)
  square : IntegralTest (forwardOrder d) θ
    (∑ i, (atoms i).second θ) (∑ i, (atoms i).second θ)
  unit : ∀ x ∈ D, gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x
  first_germ : ∀ x ∈ S, ∀ i < order d, ∀ᶠ y in 𝓝 x,
    gram.symbol i () y = modes (rawAmplitude g H 1 i) () y
  second_germ : ∀ x ∈ S, ∀ i < order d, ∀ᶠ y in 𝓝 x,
    energy.symbol i () y = modes (rawAmplitude p H H i) () y
  mean : DiagonalTest.meanTest D (forwardOrder d)
    (DiagonalTest.schurJet (forwardOrder d) (order d+d)
      gram.symbol energy.symbol square.symbol)

theorem IntegralPatch.forward (F : IntegralPatch B P S H g p tube)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) : Nonempty (ForwardPatch B P S H g p tube) := by
  have hA := Limited.sum (fun i => ((F.atoms i).limited F.θ).1)
  have hL := Limited.sum (fun i => ((F.atoms i).limited F.θ).2)
  have hx := Graph.sum (fun i => (F.atoms i).graph F.θ (hs.mono fun _ h => h.isClosed))
  obtain ⟨a,ha,hg,he⟩ := (F.gram.mixed hA hA).gram
  obtain ⟨c,hc,hl,he'⟩ := (F.energy.mixed hA hL).matrices (hx.fourier.self hs)
  obtain ⟨s,ht,hu,he''⟩ := (F.square.mixed hL hL).gram
  refine ⟨⟨F.D,F.opened,F.collar,F.inside,F.θ,F.count,F.atoms,a,c,s,
    fun i _ => ha i,fun i _ => hc i,fun i _ => ht i,hg,hl,hu,?_,?_,?_,?_⟩⟩
  · exact fun x h => mode_unit (ha 0) he (by unfold forwardOrder order; omega) (F.unit x h)
  · exact fun x h i hi => mode_recover g H 1 (F.inside (F.collar h)) (ha i) he
      (by unfold forwardOrder; omega) (F.first_germ x h i hi)
  · exact fun x h i hi => mode_recover p H H (F.inside (F.collar h)) (hc i) he'
      (by unfold forwardOrder; omega) (F.second_germ x h i hi)
  · rw [CompatibleForward,he,he',he'']
    exact DiagonalTest.schur_zero (F.gram.mixed hA hA).rep (F.energy.mixed hA hL).rep
      (F.square.mixed hL hL).rep F.opened F.mean

end BerryTabor.Polar
