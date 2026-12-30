module

public import BerryTabor.Reduction
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section


/-!
# Countably many Borel tests on the Hamiltonian space

The fixed-h observations of the true operator need no joint measurability.
Only the values of model integrals on the predetermined mesh enter.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology

abbrev Nodes (d : ℕ) := Σ j : ℕ, ↥(shellMesh d j)
def nodes (d : ℕ) : Filter (Nodes d) := comap Sigma.fst atTop
instance (d : ℕ) : (nodes d).IsCountablyGenerated := by unfold nodes; infer_instance

def node {d : ℕ} (x : Nodes d) : ℝ := x.2.val

lemma node_tendsto (d : ℕ) : Tendsto node (nodes d) (𝓝[>] (0:ℝ)) := by
  apply tendsto_def.mpr
  intro s hs
  rw [← eventually_mem_set, nodes, eventually_comap]
  filter_upwards [eventually_shell d (eventually_mem_set.mpr hs)] with j hj
  rintro ⟨k,x⟩ rfl
  exact hj _ x.property

lemma from_nodes {d : ℕ} {f : ℝ → ℝ} {a : ℝ}
    (ht : Tendsto (fun x : Nodes d => f (node x)) (nodes d) (𝓝 a)) :
    Tendsto (fun h => f (meshPoint d h)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := eventually_comap.mp (Metric.tendsto_nhds.mp ht _ hε)
  filter_upwards [dyadicScale_tendsto.eventually h, meshPoint_eventually d] with x hx hp
  exact hx ⟨_,⟨_,hp.1⟩⟩ rfl

def MeshLaw (d : ℕ) (X : ℝ → Spectrum) (r : Profile) (p : Test) (a b : ℝ) : Prop :=
  Tendsto (fun x : Nodes d => ∫ e, physicalTest p (X (node x)) ((node x)^d) e
      ∂uniformBand a b) (nodes d) (𝓝 (∫ e, r.laplace p e ∂uniformBand a b))

theorem IntervalLaw.mesh {d : ℕ} {X : ℝ → Spectrum} {r : Profile} {p : Test}
    {a b : ℝ} (H : IntervalLaw d X r p a b) : MeshLaw d X r p a b :=
  H.comp (node_tendsto d)


theorem MeshLaw.interval {d : ℕ} {X Y : ℝ → Spectrum} {r : Profile} {p : Test}
    {a b : ℝ} (H : MeshLaw d X r p a b) (hab : a < b) (hc : MeshCoupled d X Y) :
    IntervalLaw d X r p a b := by
  let B := Band.physical hab
  let u := fun h => modelAverage B p (X h) (h^d)
  let v := fun h => modelAverage B p (Y h) (h^d)
  let t := ∫ e, r.laplace p e ∂uniformBand a b
  have hd : Tendsto (fun h => u h - v (meshPoint d h)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    hc.tendsto hab p
  have hm : Tendsto (fun x : Nodes d => u (node x)) (nodes d) (𝓝 t) := by
    simp only [u, B, physical_eq]
    exact H
  have ht := (hd.sub (hd.comp (meshPoint_tendsto d))).add (from_nodes (f := u) hm)
  rw [sub_zero, zero_add] at ht
  have hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 t) := by
    apply ht.congr'
    filter_upwards [meshPoint_eventually d] with x hx
    dsimp only [Function.comp_apply]
    rw [meshPoint_of_mem hx.1]
    ring
  simp only [u, B, physical_eq] at hu
  exact hu

def tests : Set Test := ⋃ n : ℕ, (Test.countable_supported n).choose
instance : Countable tests :=
  (countable_iUnion (fun n => (Test.countable_supported n).choose_spec.1)).to_subtype

lemma rational_of_mesh {d : ℕ} {X Y : ℝ → Spectrum} {r : Profile}
    (hb : BoundedMass d X) (hc : MeshCoupled d X Y)
    (ht : ∀ (a b : ℚ), a < b → ∀ p : tests, MeshLaw d X r p.val a b) :
    RationalLaw d X r := by
  intro a b hab p
  obtain ⟨R,_,hR⟩ := p.exists_radius
  obtain ⟨n,hn⟩ := exists_nat_gt R
  have hp : p.Supported n := fun z hz => hR z (hn.trans hz)
  refine interval_law_dense (by exact_mod_cast hab) hb p hp fun δ hδ => ?_
  obtain ⟨q,hq,hs,hh⟩ := (Test.countable_supported n).choose_spec.2 p hp δ hδ
  have hm : q ∈ tests := mem_iUnion.mpr ⟨n,hq⟩
  exact ⟨q,hs,hh,(ht a b hab ⟨q,hm⟩).interval (by exact_mod_cast hab) hc⟩

end BerryTabor
