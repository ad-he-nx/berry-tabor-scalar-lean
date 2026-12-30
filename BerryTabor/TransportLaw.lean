module

public import BerryTabor.TransportAssembly
public import BerryTabor.FrameBridgeChart
public import BerryTabor.LiouvilleMatrix

@[expose] public section


/-! # Scalar Berry–Tabor law from single-chart tests

No representation of pairwise interactions, reverse graph calculus
or asymptotic assumption on spectral statistics occurs among the inputs.
The finite diagonal condition and the single-chart compression estimates
remain genuine analytical obligations.
-/
open Filter Topology MeasureTheory Set
noncomputable section
namespace BerryTabor
open IntegralActions Toroidal
open RapidModes (Patch TestCut)

namespace Foliation

variable {b n : ℕ} {ι : Type*} [Nonempty ι] {X M : Type}
    [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [MeasurableSpace M] {m : Measure M}
    (A : Foliation μ W ι b (n+2)) {k r : ι → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

structure TransportData (u : A.atlas.fixed) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (a c : ℝ) where
  size : ℕ
  base : Canonical.Cross.Partition m (Fin size) (n+2) X
  chart : ∀ e : Patch (A.chartDomain u a c), Polar.DiagonalChart P e.K
    (A.chartAction u e.chart ∘ coord _) (g e.chart) (p e.chart)
  source : ∀ e : Patch (A.chartDomain u a c), ∀ S ⊆ (chart e).D, IsCompact S →
    Canonical.Transport.FiniteModel base (chart e).θ (chart e).A S (A.fullTube e.chart S)
      ((n+2)+((n+2)+1))

def transportCharts {u : A.atlas.fixed} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {a c : ℝ}
    (D : A.TransportData g p u P a c) : A.PolarQuantization g p u P a c where
  chart e := (D.chart e).chart
  separated e f _ x y hd := by
    obtain ⟨x',y',hx,hy,hd⟩ := A.tube_enlarge x y (D.chart e).opened (D.chart f).opened
      (D.chart e).inside (D.chart f).inside hd
    have hu := (D.source e _ x'.inside x'.compact).localize
    have hv := (D.source f _ y'.inside y'.compact).localize
    have ha := (D.chart e).gram.bound (D.chart e).gramRegular
    have hb := (D.chart f).gram.bound (D.chart f).gramRegular
    exact ⟨x',y',hx,hy,(hu.separated hv ha hb x'.compact y'.compact hd).overlap x' y'⟩

structure TransportInputs (u : A.atlas.fixed) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) : Prop where
  graph : ∀ᶠ h : ℝ in 𝓝[>] 0, CompactGraph (P h)
  count : ∀ a c (V : PhaseWindow μ (A.atlas.energy u) a c),
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → V.band.ν ≪ volume →
      UpperWeyl (n+2) (bands P a c) V.band.mass
  charts : ∀ a c, PhaseWindow μ (A.atlas.energy u) a c →
    A.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.TransportData g p u P a c)

theorem transport_poisson (m : Measure M) :
    Prevalent A.atlas.shift (fun u => A.atlas.atlas.regular u ∧
      ∀ P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m, A.TransportInputs g p u P →
        (∀ a c : ℝ, ∃ Z : ℝ → Spectrum,
          ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a c) (Z h)) ∧
        A.Law u P ∧ AllOrigins μ (A.atlas.energy u) W P (n+2)) := by
  let G := A.atlas.atlas
  let r := A.polarRecipe g p
  obtain ⟨D,hD,hp,hk⟩ := G.prepared A.atlas.shift_continuous
    (fun q j => RapidModes.rule (RapidModes.physicalRecipe r j) q)
  refine ⟨D,hD,fun u hu => ⟨(hp u hu).1,?_⟩,hk⟩
  intro P ht
  have hd := DiscreteFamily.of_graph ht.graph
  suffices hh : A.Law u P from
    ⟨fun a c => ⟨_,hd.read a c⟩,hh,all_origins (by omega) hh⟩
  intro a c V hw
  have hj := V.projects A.partition hw (fun i => (G.smooth u i).continuous.measurable)
    (A.atlas.energy_action u)
  have ha := hj.ac (G.smooth u) (G.nonzero u (hp u hu).1)
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, (bands P a c h).J = Icc a c :=
    .of_forall fun _ => physicalBand_interval _ _ _
  have hcount : UpperWeyl (n+2) (bands P a c) V.band.mass :=
    ht.count a c V hw ha
  have hm := A.polar_microlocal g p (V := V.band)
    (ht.graph.mono fun _ h => h.selfAdjoint) ⟨A.transportCharts g p (ht.charts a c V hw).some⟩
  have h := G.upper_conclusion r u V.band (bands P a c) (hp u hu).1
    (hp u hu).2 hj hb hcount (hm.operators.localComparison hd)
  exact ⟨ha,fun Z hz => V.absolute_poisson_of_multiplicity ha hb h (hd.multiplicity hz)⟩

end Foliation
end BerryTabor
end

noncomputable section
namespace BerryTabor
open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Rare.Box (Point)
open scoped ContDiff ENNReal

variable {b d : ℕ} {ι : Type*} {X : Type} [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Liouville
variable [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X] [Nonempty ι]
    {n : ℕ} (A : Liouville μ W ι b (n+2))
open Parametrization (family covers)

open Toroidal

variable [IsLocallyFiniteMeasure μ] {k r : ι × X → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (k j))
    {M : Type} [MeasurableSpace M] (m : Measure M)


def TransportAnalytic (u : A.foliation.atlas.fixed) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) : Prop :=
  LocalFourier μ (A.foliation.atlas.energy u) P (n+2) ∧
  ∀ a c, PhaseWindow μ (A.foliation.atlas.energy u) a c →
    A.foliation.atlas.energy u ⁻¹' Icc a c ⊆ W → Nonempty (A.foliation.TransportData g p u P a c)

theorem shifted_transport (ha : A.Affine) :
    Prevalent A.foliation.atlas.shift (fun u =>
      A.Regular (A.foliation.atlas.energy u) ∧
      ((∀ t, IsCompact (A.foliation.atlas.energy u ⁻¹' Iic t)) → ∀ P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
        A.TransportAnalytic g p m u P →
          Prediction μ W (A.foliation.atlas.energy u) P (n+2))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.foliation.transport_poisson g p m
  refine ⟨D,hD,fun u hu => ⟨A.regular (A.foliation.nondegenerate (A.affine ha) (hp u hu).1),?_⟩,hk⟩
  intro hf P hP
  have hi : A.foliation.TransportInputs g p u P := by
    refine ⟨hP.1.graph,fun _ c V _ _ => ?_,hP.2⟩
    exact hP.1.upper V ⟨1,zero_lt_one,measure_ne_top_of_subset
      (preimage_mono Icc_subset_Iic_self) (hf (c+1)).measure_lt_top.ne⟩
  obtain ⟨hr,hl,hor⟩ := (hp u hu).2 P hi
  exact prediction_of_law (A.window u hf)
    (fun a c V hw => (hl a c V hw).choose) hr hor

theorem transport_poisson (ha : A.Affine) :
    Prevalent A.foliation.atlas.vary (fun f =>
      A.Regular f.val ∧
      ((∀ t, IsCompact (f.val ⁻¹' Iic t)) → ∀ P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
        A.TransportAnalytic g p m (A.foliation.atlas.encode f) P →
          Prediction μ W f.val P (n+2))) := by
  have h := A.foliation.atlas.prevalent_functions (A.shifted_transport g p m ha)
  simp only [PhaseAtlas.encode_energy] at h
  exact h

end Liouville
end BerryTabor

end

noncomputable section
namespace BerryTabor.Liouville

open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Toroidal Toroidal.FourierLocal
open scoped ContDiff ENNReal

variable {b n : ℕ} {ι : Type*} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}
    [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X] [Nonempty ι]
    (A : Liouville μ W ι b (n+2)) [IsLocallyFiniteMeasure μ]
    {r k : ι × X → ℕ}
    (g : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (r j))
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.foliation.O j) (k j))
    {M : Type} [TopologicalSpace M] [ChartedSpace (Model (n+2)) M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,Model (n+2)) ∞ M] (m : Measure M) (π : X → M)

theorem transport_closed (ha : A.Affine) :
    Prevalent A.foliation.atlas.vary (fun f =>
      A.Regular f.val ∧
      ((∀ t, IsCompact (f.val ⁻¹' Iic t)) → ∀ P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
        (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) →
        ClosedCalculus m π μ f.val P (n+2) →
        (∀ a c, PhaseWindow μ f.val a c → f.val ⁻¹' Icc a c ⊆ W →
          Nonempty (A.foliation.TransportData g p (A.foliation.atlas.encode f) P a c)) →
          Prediction μ W f.val P (n+2))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.transport_poisson g p m ha
  refine ⟨D,hD,fun f hf => ⟨(hp f hf).1,?_⟩,hk⟩
  intro hc P hs hS hq
  apply (hp f hf).2 hc
  unfold TransportAnalytic
  rw [PhaseAtlas.encode_energy]
  exact ⟨(hS.configuration hs).localFourier hs,hq⟩

theorem transport_perturbations (ha : A.Affine)
    (hW : IsCompact (closure W))
    (U : Set A.foliation.atlas.Modifications) (hU : U ∈ 𝓝 0) :
    ∃ (Q : ProbabilityMeasure A.foliation.atlas.Modifications)
      (K : Set A.foliation.atlas.Modifications), IsCompact K ∧ K ⊆ U ∧
      (∀ᵐ v ∂(Q : Measure A.foliation.atlas.Modifications), v ∈ K) ∧
      ∀ f : A.foliation.atlas.Field, (∀ t, IsCompact (f.val ⁻¹' Iic t)) →
        ∀ᵐ v ∂(Q : Measure A.foliation.atlas.Modifications),
          let u := A.foliation.atlas.encode (A.foliation.atlas.vary f v)
          HasCompactSupport v.val.val ∧ A.Regular (f.val + v.val.val) ∧
          ∀ P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
            (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) →
            ClosedCalculus m π μ (f.val + v.val.val) P (n+2) →
            (∀ a c, PhaseWindow μ (f.val + v.val.val) a c →
              (f.val + v.val.val) ⁻¹' Icc a c ⊆ W →
              Nonempty (A.foliation.TransportData g p u P a c)) →
            Prediction μ W (f.val + v.val.val) P (n+2) := by
  obtain ⟨_,_,hp,hq⟩ := A.transport_closed g p m π ha
  obtain ⟨Q,K,hK,hs,hm,hh⟩ := hq U hU
  refine ⟨Q,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh f] with v hv
  obtain ⟨hn,ht⟩ := hp _ hv
  refine ⟨A.foliation.atlas.modification_compact hW v,?_⟩
  rw [show f.val + v.val.val = (A.foliation.atlas.vary f v).val from
    (funext (A.foliation.atlas.vary_apply f v)).symm]
  exact ⟨hn,ht (A.foliation.atlas.vary_proper A.open_chart hW hf v)⟩

end BerryTabor.Liouville
