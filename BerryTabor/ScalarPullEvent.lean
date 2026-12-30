module

public import BerryTabor.ScalarHamiltonian
public import BerryTabor.ScalarBorelQuantized

@[expose] public section


/-! # Transporting a common measurable event back to physical functions -/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    [IsManifold 𝓘(ℝ,Space ((n+2)+(n+2))) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X]
    [CompactSpace M]
    (T : TorusCover μ W P ι) (h : P.Smooth ((n+2)+(n+2))) (hv : P.PhaseVolume μ)
    {k : ℕ} {N : ℕ} (C : Coefficients P k N)
open Rare.Box (Point)

variable [Nonempty T.Index]

def readField (f : T.Hamiltonian) : (T.liouville h hv).foliation.atlas.Field :=
  ⟨f.val,((T.liouville h hv).smooth_iff _).mp f.invariant.1,
    fun x y he => f.invariant.2 x y ((T.leaf h hv x y).mp he)⟩

theorem continuous_read : Continuous (T.readField h hv) := by
  apply continuous_induced_rng.2
  apply continuous_induced_rng.2
  apply continuous_pi
  intro i
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  let e := Parametrization.family ((n+2)+(n+2)) X i
  exact (Hamiltonian.family (T := T) ⟨e.map,e.smooth⟩).joint k

theorem read_translate (f : T.Hamiltonian) (v : T.Variations h hv) :
    T.readField h hv (f.vary (T.unpack h hv v)) =
      (T.liouville h hv).foliation.atlas.vary (T.readField h hv f) v := by
  let L := (T.liouville h hv).foliation.atlas
  apply L.encode_injective
  apply congrArg L.encode
  have he : ∀ a b : L.Field, a.val = b.val → a = b := by
    rintro ⟨x,_,_⟩ ⟨y,_,_⟩ hh
    change x = y at hh
    subst y
    rfl
  exact he _ _ (funext fun x => (L.vary_apply (T.readField h hv f) v x).symm)

theorem pull_event {D : (T.liouville h hv).foliation.atlas.Field → Prop}
    (hd : BerryTabor.Prevalent (T.liouville h hv).foliation.atlas.vary D)
    {G : T.Hamiltonian → Prop} (ht : ∀ f, D (T.readField h hv f) → G f) :
    BerryTabor.Prevalent Hamiltonian.vary G := by
  obtain ⟨B,hB,hp,hq⟩ := hd
  refine ⟨T.readField h hv ⁻¹' B,(T.continuous_read h hv).measurable hB,
    fun f hf => ht f (hp _ hf),?_⟩
  intro U hU
  let e := T.identify h hv
  have he : e 0 = 0 := T.unpack_zero h hv
  have hu : e ⁻¹' U ∈ 𝓝 0 := e.continuous.continuousAt.preimage_mem_nhds (he.symm ▸ hU)
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := hq _ hu
  have hb : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  refine ⟨ν.map e,e '' K,hK.image e.continuous,image_subset_iff.mpr hs,?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,hb.ae_map_iff]
    exact hm.mono fun _ hr => mem_image_of_mem e hr
  intro f
  rw [ProbabilityMeasure.toMeasure_map,hb.ae_map_iff]
  filter_upwards [hh (T.readField h hv f)] with v hv'
  change T.readField h hv (f.vary (T.unpack h hv v)) ∈ B
  rwa [T.read_translate h hv]

end BerryTabor.Canonical.Unity.TorusCover
