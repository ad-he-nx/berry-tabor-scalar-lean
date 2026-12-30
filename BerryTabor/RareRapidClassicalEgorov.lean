module

public import BerryTabor.RareRapidEgorov
public import BerryTabor.RareRapidClassicalLaw

@[expose] public section


/-!
# Local unitary conjugation on the original angle tori

The only chart comparisons here are forward and reverse microlocal
unitarity, Egorov conjugation of the original physical operator and
separation on disjoint physical supports. The latter is only imposed
between distinct original charts.
-/

open Filter Set Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BerryTabor

namespace Symbol

variable {F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem Remainder.pull {Q : Family (Operators F)} {K : ℕ}
    (h : Remainder K Q) (e : G ≃ₗᵢ[ℂ] F) :
    Remainder K (pullFamily e Q) := by
  obtain ⟨C,hC,ht⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [ht] with t hs
  unfold pullFamily pulled
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (identify_bound _)).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (identify_bound _)).trans hs)

end Symbol

open Symbol IntegralActions

namespace Toroidal.Angular

open RapidModes

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d k : ℕ} {P : ℝ → Y →ₗ.[ℂ] Y} {S : Set (Space d)} {H : Space d → ℝ}
    {p : Prescription d k}

theorem action_bound (θ : Offset d) {D : Set (Space d)} (a : TestCut D) :
    Remainder 0 (actionOperator θ a) :=
  (a.bound θ).pull (torusUnitary d)

structure UnitaryChart (P : ℝ → Y →ₗ.[ℂ] Y) (S : Set (Space d))
    (H : Space d → ℝ) (p : Prescription d k) where
  mask : Collar S H
  D : Set (Space d)
  opened : IsOpen D
  collar : S ⊆ D
  θ : Offset d
  U : ℝ → Physical d →L[ℂ] Y
  conjugation : ∀ a : TestCut D,
    EgorovEstimate d P (mask.weyl p θ) (actionOperator θ a) U

def UnitaryChart.intertwiner (D : UnitaryChart P S H p) :
    Intertwiner P S H p where
  mask := D.mask
  D := D.D
  opened := D.opened
  collar := D.collar
  θ := D.θ
  U := D.U
  estimate a := (D.conjugation a).comparison (action_bound D.θ a)

variable {ι X : Type*} {depth : ι → ℕ} {O : ι → Set (Space d)}
    {sym : ι → Space d → ℝ} {presc : ∀ j, Prescription d (depth j)}
    {tube : ι → Set (Space d) → Set X}

structure UnitaryCharts (P : ℝ → Y →ₗ.[ℂ] Y) (O : ι → Set (Space d))
    (sym : ι → Space d → ℝ) {depth : ι → ℕ} (presc : ∀ j, Prescription d (depth j))
    (tube : ι → Set (Space d) → Set X) where
  chart : ∀ c : Patch O, UnitaryChart P c.K (sym c.chart) (presc c.chart)
  disjoint : ∀ c e : Patch O, c.chart ≠ e.chart →
    ∀ (a : TestCut (chart c).D) (b : TestCut (chart e).D),
      Disjoint (tube c.chart (tsupport a.χ)) (tube e.chart (tsupport b.χ)) →
      Remainder (d+1) (Overlap (chart c).U (chart e).U
        (actionOperator (chart c).θ a) (actionOperator (chart e).θ b))

def UnitaryCharts.transports (T : UnitaryCharts P O sym presc tube) :
    Transports P O sym presc tube where
  localMap c := (T.chart c).intertwiner
  cross := T.disjoint

end Toroidal.Angular

namespace Foliation

open Toroidal

variable {b n : ℕ} {X Y : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {ι : Type*} [Nonempty ι] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (A : Foliation μ W ι b (n+2)) {k : ι → ℕ}
    (p : ∀ j, Angular.Prescription (n+2) (k j))

def UnitaryQuantization (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) (a c : ℝ) :=
  Angular.UnitaryCharts P
    (fun j => coord _ ⁻¹' (A.O j ∩ A.chartAction u j ⁻¹' Ioo a c))
    (fun j => A.chartAction u j ∘ coord _) p A.fullTube

structure EgorovInputs (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) : Prop where
  graph : ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (P h)
  count : PhaseTrace μ (A.atlas.energy u) (n+2) P ∨
    ∀ a c, PhaseWindow μ (A.atlas.energy u) a c → A.atlas.energy u ⁻¹' Icc a c ⊆ W →
      Resolution μ (A.atlas.energy u) a c (n+2) P
  charts : ∀ a c, PhaseWindow μ (A.atlas.energy u) a c →
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.UnitaryQuantization p u P a c)

theorem EgorovInputs.classical {A : Foliation μ W ι b (n+2)}
    {p : ∀ j, Angular.Prescription (n+2) (k j)}
    {u : A.atlas.fixed} {P : ℝ → Y →ₗ.[ℂ] Y} (h : A.EgorovInputs p u P) :
    A.ClassicalInputs p u P :=
  ⟨h.graph,h.count,fun a c V hw => ⟨Angular.UnitaryCharts.transports (h.charts a c V hw).some⟩⟩

theorem egorov_poisson (Y : Type) [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] :
    Prevalent A.atlas.shift (fun u => A.atlas.atlas.regular u ∧
      ∀ P : ℝ → Y →ₗ.[ℂ] Y, A.EgorovInputs p u P →
        (∀ a c : ℝ, ∃ Z : ℝ → Spectrum,
          ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a c) (Z h)) ∧
        A.Law u P ∧ AllOrigins μ (A.atlas.energy u) W P (n+2)) := by
  obtain ⟨D,hD,hp,hk⟩ := A.classical_poisson p Y
  exact ⟨D,hD,fun u hu => ⟨(hp u hu).1,fun P ht => (hp u hu).2 P ht.classical⟩,hk⟩

end Foliation
end BerryTabor
