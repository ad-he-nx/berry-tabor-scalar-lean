module

public import BerryTabor.MatchingSmoothCharts

@[expose] public section


/-!
# Prevalence on functions on the phase space

The background is an actual smooth scalar-valued function on the ambient
space. Smoothness is tested in the chosen cover and leaf invariance is
imposed pointwise. Variations can have arbitrary support inside the closed
window. The probability law supplied by the atlas theorem maps continuously
into this space of variations, independently of the background.
-/
noncomputable section
namespace BerryTabor.PhaseAtlas

open Filter MeasureTheory Set Topology
open Rare.Box (Point)
open scoped ContDiff

variable {b d : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {O : ℕ → Set (Point d)} {P : ActionPartition μ W O}
    (A : PhaseAtlas P b)

/-- A smooth function on the ambient phase space, constant on the leaves. -/
structure Field where
  val : X → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (val ∘ A.chart i)
  invariant : ∀ ⦃x y : X⦄, A.rel x y → val x = val y

def encode (f : A.Field) : A.fixed :=
  ⟨fun i => ⟨f.val ∘ A.chart i,f.smooth i⟩,fun _ _ _ _ h => f.invariant h⟩

theorem encode_energy (f : A.Field) : A.energy (A.encode f) = f.val := by
  funext x
  obtain ⟨i,y,rfl⟩ := A.cover x
  exact A.energy_chart (A.encode f) i y

theorem encode_injective : Function.Injective A.encode := by
  rintro ⟨f,hf,ef⟩ ⟨g,hg,eg⟩ h
  have he := congrArg A.energy h
  rw [A.encode_energy,A.encode_energy] at he
  change f = g at he
  subst g
  rfl

instance : TopologicalSpace A.Field := TopologicalSpace.induced A.encode inferInstance
instance : T2Space A.Field := (IsEmbedding.induced A.encode_injective).t2Space
instance : MeasurableSpace A.Field := borel _
instance : BorelSpace A.Field := ⟨rfl⟩

def decode (u : A.fixed) : A.Field where
  val := A.energy u
  smooth i := by
    rw [show A.energy u ∘ A.chart i = (u.val i).val from funext (A.energy_chart u i)]
    exact (u.val i).smooth
  invariant _ _ h := A.energy_eq u h

theorem encode_decode (u : A.fixed) : A.encode (A.decode u) = u :=
  Subtype.ext (funext fun i => Cube.variation_eq (funext (A.energy_chart u i)))

theorem encode_continuous : Continuous A.encode := continuous_induced_dom

theorem decode_continuous : Continuous A.decode := by
  apply continuous_induced_rng.2
  rw [show A.encode ∘ A.decode = id from funext A.encode_decode]
  exact continuous_id

def fieldEquiv : A.Field ≃ₜ A.fixed where
  toFun := A.encode
  invFun := A.decode
  left_inv _ := A.encode_injective (A.encode_decode _)
  right_inv := A.encode_decode
  continuous_toFun := A.encode_continuous
  continuous_invFun := A.decode_continuous

theorem field_family {r : ℕ} {σ : Point r → X} (hσ : A.SmoothPlot σ) :
    Cube.Family (fun f : A.Field => f.val ∘ σ) := by
  have he' {x : Point r} {i : ℕ} {g : Point r → Point b}
      (he : σ =ᶠ[𝓝 x] A.chart i ∘ g) (f : A.Field) :
      f.val ∘ σ =ᶠ[𝓝 x] ((A.encode f).val i).val ∘ g := he.fun_comp f.val
  constructor
  · intro f
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨i,g,hg,he⟩ := hσ x
    exact ((f.smooth i).comp hg).contDiffAt.congr_of_eventuallyEq (he' he f)
  intro k
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f,x⟩
  obtain ⟨i,g,hg,he⟩ := hσ x
  have hf : Cube.Family (fun f : A.Field => ((A.encode f).val i).val) :=
    (show Cube.Family (fun f : Batch.FunctionSpace b => f.val) from
      ⟨fun f => f.smooth,Cube.variation_joint b⟩).reparam
        ((continuous_apply i).comp (continuous_subtype_val.comp A.encode_continuous))
  apply (((hf.comp (Cube.Family.constant hg)).joint k).continuousAt).congr_of_eventuallyEq
  have hs : Tendsto Prod.snd (𝓝 (f,x)) (𝓝 x) := continuous_snd.continuousAt
  filter_upwards [hs.eventually (eventually_eventually_nhds.mpr he)] with z hz
  exact ((he' hz z.1).iteratedFDeriv ℝ k).eq_of_nhds

/-- All smooth parametrizations give exactly the original smooth topology. -/
theorem field_continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → A.Field} :
    Continuous f ↔ ∀ (r : ℕ) (σ : Point r → X), A.SmoothPlot σ →
      Cube.Family (fun z => (f z).val ∘ σ) := by
  constructor
  · exact fun hf _ _ hσ => (A.field_family hσ).reparam hf
  intro hu
  apply continuous_induced_rng.2
  apply continuous_induced_rng.2
  apply continuous_pi
  intro i
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (hu b (A.chart i) (A.chart_smoothPlot i)).joint k

theorem field_continuous [TopologicalSpace X] (ho : ∀ i, IsOpenMap (A.chart i)) (f : A.Field) :
    Continuous f.val := by
  apply continuous_def.mpr
  intro s hs
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨i,y,rfl⟩ := A.cover x
  exact mem_of_superset ((ho i _ (hs.preimage (f.smooth i).continuous)).mem_nhds
    ⟨y,hx,rfl⟩) (image_preimage_subset (A.chart i) (f.val ⁻¹' s))

variable [TopologicalSpace X]

/-- Variations on the full closed window. -/
def Modifications := {f : A.Field // tsupport f.val ⊆ closure W}

instance : TopologicalSpace A.Modifications := inferInstanceAs
  (TopologicalSpace {f : A.Field // tsupport f.val ⊆ closure W})
instance : T2Space A.Modifications := inferInstanceAs
  (T2Space {f : A.Field // tsupport f.val ⊆ closure W})
instance : MeasurableSpace A.Modifications := borel _
instance : BorelSpace A.Modifications := ⟨rfl⟩

def includeProbe (v : A.probes) : A.Modifications :=
  ⟨A.decode ⟨v.val,v.property.1⟩,A.probe_support v⟩

instance : Zero A.Modifications := ⟨A.includeProbe 0⟩

theorem includeProbe_continuous : Continuous A.includeProbe :=
  (A.decode_continuous.comp (f := fun v : A.probes => (⟨v.val,v.property.1⟩ : A.fixed))
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

def vary (f : A.Field) (v : A.Modifications) : A.Field :=
  A.decode (A.encode f + A.encode v.val)

theorem vary_apply (f : A.Field) (v : A.Modifications) (x : X) :
    (A.vary f v).val x = f.val x + v.val.val x := by
  obtain ⟨i,y,rfl⟩ := A.cover x
  exact A.energy_chart (A.encode f + A.encode v.val) i y

theorem vary_continuous (f : A.Field) : Continuous (A.vary f) :=
  A.decode_continuous.comp
    (continuous_const.add (A.encode_continuous.comp continuous_subtype_val))

theorem vary_encode (f : A.Field) (v : A.probes) :
    A.encode (A.vary f (A.includeProbe v)) = A.shift (A.encode f) v := by
  unfold vary includeProbe
  rw [A.encode_decode]
  change A.encode f + A.encode (A.decode ⟨v.val,v.property.1⟩) = _
  rw [A.encode_decode]
  rfl

theorem prevalent_functions {goal : A.fixed → Prop} (h : Prevalent A.shift goal) :
    Prevalent A.vary (fun f => goal (A.encode f)) := by
  obtain ⟨D,hD,hh,hk⟩ := h
  have hm := A.encode_continuous.measurable hD
  refine ⟨A.encode ⁻¹' D,hm,fun u hu => hh _ hu,?_⟩
  intro U hU
  have hv := A.includeProbe_continuous
  have hu : A.includeProbe ⁻¹' U ∈ 𝓝 0 :=
    hv.continuousAt.preimage_mem_nhds hU
  obtain ⟨Q,K,hK,hs,ha,ht⟩ := hk _ hu
  refine ⟨Q.map A.includeProbe,A.includeProbe '' K,hK.image hv,image_subset_iff.mpr hs,?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hv.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ A.includeProbe '' K} from (hK.image hv).measurableSet)]
    exact ha.mono fun _ h => mem_image_of_mem _ h
  intro u
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hv.measurable.aemeasurable
    (show MeasurableSet {v | A.vary u v ∈ A.encode ⁻¹' D} from
      (A.vary_continuous u).measurable hm)]
  filter_upwards [ht (A.encode u)] with v h
  rwa [mem_preimage,A.vary_encode]

end BerryTabor.PhaseAtlas
