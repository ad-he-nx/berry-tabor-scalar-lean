module

public import BerryTabor.ProductHamiltonian

@[expose] public section


/-!
# Topology of ambient smooth variations

A chart family in the probe space determines a single leaf-constant function.
Its support is contained in the closure of the variation window. Its smooth
topology can be tested on arbitrary maps locally admitting smooth chart
coordinates. In particular compact families stay compact when pulled back
to any compatible collection of smooth charts.
-/

noncomputable section
namespace BerryTabor.PhaseAtlas

open Filter MeasureTheory Set Topology
open Rare.Box (Point)
open scoped ContDiff

variable {b d : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {O : ℕ → Set (Point d)} {P : ActionPartition μ W O}
    (A : PhaseAtlas P b)

def probeFunction (v : A.probes) : X → ℝ := A.energy ⟨v.val,v.property.1⟩

theorem probe_chart (v : A.probes) (i : ℕ) (x : Point b) :
    A.probeFunction v (A.chart i x) = (v.val i).val x :=
  A.energy_chart ⟨v.val,v.property.1⟩ i x

theorem probe_outside (v : A.probes) {x : X} (hx : x ∉ W) :
    A.probeFunction v x = 0 := by
  obtain ⟨i,y,rfl⟩ := A.cover x
  rw [A.probe_chart]
  exact v.property.2 i y hx

theorem probe_leaf (v : A.probes) {x y : X} (h : A.rel x y) :
    A.probeFunction v x = A.probeFunction v y :=
  A.energy_eq ⟨v.val,v.property.1⟩ h

theorem probe_shift (u : A.fixed) (v : A.probes) (x : X) :
    A.energy (A.shift u v) x = A.energy u x + A.probeFunction v x := rfl

theorem probe_support [TopologicalSpace X] (v : A.probes) :
    tsupport (A.probeFunction v) ⊆ closure W :=
  closure_mono fun _ hx => by_contra fun h => hx (A.probe_outside v h)

theorem probe_compact [TopologicalSpace X] (hW : IsCompact (closure W)) (v : A.probes) :
    HasCompactSupport (A.probeFunction v) :=
  hW.of_isClosed_subset (isClosed_tsupport _) (A.probe_support v)

theorem probe_joint [TopologicalSpace X] (ho : ∀ i, IsOpenMap (A.chart i)) :
    Continuous (Function.uncurry A.probeFunction) := by
  apply continuous_def.mpr
  intro s hs
  rw [isOpen_iff_mem_nhds]
  rintro ⟨v,x⟩ hx
  obtain ⟨i,y,rfl⟩ := A.cover x
  let F := Prod.map (id : A.probes → A.probes) (A.chart i)
  have ho' : IsOpenMap F := IsOpenMap.id.prodMap (ho i)
  have hc : Continuous (fun z : A.probes × Point b => (z.1.val i).val z.2) :=
    (Cube.variation_joint b).continuous.comp (f := fun z : A.probes × Point b => (z.1.val i,z.2))
      (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)
  have he : Function.uncurry A.probeFunction ∘ F =
      fun z : A.probes × Point b => (z.1.val i).val z.2 := funext fun _ => A.probe_chart _ _ _
  have hu : IsOpen (F ⁻¹' (Function.uncurry A.probeFunction ⁻¹' s)) := by
    rw [← preimage_comp,he]
    exact hs.preimage hc
  exact mem_of_superset ((ho' _ hu).mem_nhds ⟨(v,y),hx,rfl⟩) (image_preimage_subset _ _)

def probeContinuous [TopologicalSpace X] (ho : ∀ i, IsOpenMap (A.chart i)) (v : A.probes) :
    C(X,ℝ) :=
  ⟨A.probeFunction v,(A.probe_joint ho).comp
    ((continuous_const (y := v)).prodMk continuous_id)⟩

theorem continuous_probeContinuous [TopologicalSpace X] (ho : ∀ i, IsOpenMap (A.chart i)) :
    Continuous (A.probeContinuous ho) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (A.probe_joint ho)

/-- A map into the phase space having smooth local lifts through the atlas. -/
def SmoothPlot {r : ℕ} (σ : Point r → X) : Prop :=
  ∀ x, ∃ (i : ℕ) (g : Point r → Point b), ContDiff ℝ ∞ g ∧ σ =ᶠ[𝓝 x] A.chart i ∘ g

theorem chart_smoothPlot (i : ℕ) : A.SmoothPlot (A.chart i) :=
  fun _ => ⟨i,id,contDiff_id,.rfl⟩

theorem smoothPlot_of_local {r : ℕ} {σ : Point r → X}
    (hσ : ∀ x, ∃ (i : ℕ) (g : Point r → Point b) (U : Set (Point r)),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ EqOn σ (A.chart i ∘ g) U) :
    A.SmoothPlot σ := by
  intro x
  obtain ⟨i,g,U,ho,hx,hg,he⟩ := hσ x
  obtain ⟨ε,hε,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨p,hp,he'⟩ := Cube.extend_coordinates ho Metric.isClosed_closedBall hb hg
  refine ⟨i,p,hp,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x hε] with y hy
  exact (he (hb hy)).trans (congrArg (A.chart i) (he' hy).symm)

theorem plot_family {r : ℕ} {σ : Point r → X} (hσ : A.SmoothPlot σ) :
    Cube.Family (fun v : A.probes => A.probeFunction v ∘ σ) := by
  have he' {x : Point r} {i : ℕ} {g : Point r → Point b}
      (he : σ =ᶠ[𝓝 x] A.chart i ∘ g) (v : A.probes) :
      A.probeFunction v ∘ σ =ᶠ[𝓝 x] (v.val i).val ∘ g := by
    filter_upwards [he] with y hy
    exact (congrArg (A.probeFunction v) hy).trans (A.probe_chart v i (g y))
  constructor
  · intro v
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨i,g,hg,he⟩ := hσ x
    exact ((v.val i).smooth.comp hg).contDiffAt.congr_of_eventuallyEq (he' he v)
  intro k
  apply continuous_iff_continuousAt.mpr
  rintro ⟨v,x⟩
  obtain ⟨i,g,hg,he⟩ := hσ x
  have hf : Cube.Family (fun v : A.probes => (v.val i).val) :=
    (show Cube.Family (fun f : Batch.FunctionSpace b => f.val) from
      ⟨fun f => f.smooth,Cube.variation_joint b⟩).reparam
        ((continuous_apply i).comp continuous_subtype_val)
  apply (((hf.comp (Cube.Family.constant hg)).joint k).continuousAt).congr_of_eventuallyEq
  have hs : Tendsto Prod.snd (𝓝 (v,x)) (𝓝 x) := continuous_snd.continuousAt
  filter_upwards [hs.eventually (eventually_eventually_nhds.mpr he)] with z hz
  exact ((he' hz z.1).iteratedFDeriv ℝ k).eq_of_nhds

theorem continuous_iff_plots {Z : Type*} [TopologicalSpace Z] {v : Z → A.probes} :
    Continuous v ↔ ∀ (r : ℕ) (σ : Point r → X), A.SmoothPlot σ →
      Cube.Family (fun z => A.probeFunction (v z) ∘ σ) := by
  constructor
  · exact fun hv _ _ hσ => (A.plot_family hσ).reparam hv
  intro hu
  apply continuous_induced_rng.2
  apply continuous_pi
  intro i
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h := (hu b (A.chart i) (A.chart_smoothPlot i)).joint k
  have hh (z : Z) : A.probeFunction (v z) ∘ A.chart i = ((v z).val i).val :=
    funext (A.probe_chart (v z) i)
  simp_rw [hh] at h
  exact h

end BerryTabor.PhaseAtlas
