module

public import BerryTabor.ShiftLaw

@[expose] public section


/-!
# Countable observations for all paths of shifts

Within each dyadic shell only finitely many resolutions and shifts are
needed. The mesh criterion below is equivalent to convergence along every
path, including paths chosen in dependence on the Hamiltonian.
-/

noncomputable section

namespace BerryTabor

open MeasureTheory Set Filter Topology

abbrev ShiftNodes (d m : ℕ) := Σ j : ℕ, ↥(shiftedMesh d m j)

def shiftNodes (d m : ℕ) : Filter (ShiftNodes d m) := comap Sigma.fst atTop
instance (d m : ℕ) : (shiftNodes d m).IsCountablyGenerated := by unfold shiftNodes; infer_instance

variable {d m : ℕ} {a b : ℝ} {r : Profile} {p : Test} {X : ℝ → Shift m → Spectrum}

def ShiftNodes.h (x : ShiftNodes d m) : ℝ := x.2.val.1
def ShiftNodes.u (x : ShiftNodes d m) : Shift m := unshift x.2.val.2

lemma shiftNodes_tendsto (d m : ℕ) :
    Tendsto ShiftNodes.h (shiftNodes d m) (𝓝[>] (0:ℝ)) := by
  apply tendsto_def.mpr
  intro s hs
  rw [← eventually_mem_set, shiftNodes, eventually_comap]
  filter_upwards [eventually_shell d (eventually_mem_set.mpr hs)] with j hj
  rintro ⟨k,x⟩ rfl
  exact hj _ (Finset.mem_product.mp x.property).1

lemma from_shiftNodes {f : ℝ → Shift m → ℝ} {a : ℝ}
    (ht : Tendsto (fun x : ShiftNodes d m => f x.h x.u) (shiftNodes d m) (𝓝 a))
    (s : ℝ → Shift m) :
    Tendsto (fun h => f (meshPoint d h) (roundShift d (dyadicScale h) (s h)))
      (𝓝[>] (0:ℝ)) (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := eventually_comap.mp (Metric.tendsto_nhds.mp ht _ hε)
  filter_upwards [dyadicScale_tendsto.eventually he, meshPoint_eventually d] with h hh hp
  let u := roundShift d (dyadicScale h) (s h)
  have hu : (meshPoint d h, fun i => (u i : ℝ)) ∈ shiftedMesh d m (dyadicScale h) :=
    Finset.mem_product.mpr ⟨hp.1, Fintype.mem_piFinset.mpr fun i =>
      (unitMesh_covers d (dyadicScale h) (s h i).property).choose_spec.1⟩
  have hr := hh ⟨_,⟨_,hu⟩⟩ rfl
  simpa only [ShiftNodes.h, ShiftNodes.u, unshift_coe] using hr

def ShiftMeshLaw (d : ℕ) (X : ℝ → Shift m → Spectrum) (r : Profile)
    (p : Test) (a b : ℝ) : Prop :=
  Tendsto (fun x : ShiftNodes d m => ∫ e, physicalTest p (X x.h x.u) (x.h^d) e
      ∂uniformBand a b) (shiftNodes d m) (𝓝 (∫ e, r.laplace p e ∂uniformBand a b))

theorem shiftMeshLaw_of_sections
    (hh : ∀ s : ℝ → Shift m, IntervalLaw d (fun h => X h (s h)) r p a b) :
    ShiftMeshLaw d X r p a b := by
  let f (h : ℝ) (u : Shift m) := ∫ e, physicalTest p (X h u) (h^d) e ∂uniformBand a b
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu := uniform_of_sections (f := f)
    (a := ∫ e, r.laplace p e ∂uniformBand a b) hh hε
  filter_upwards [(shiftNodes_tendsto d m).eventually hu] with x hx
  exact hx x.u

theorem ShiftMeshLaw.interval (hh : ShiftMeshLaw d X r p a b) (hab : a < b)
    (hc : RoundsTo d X X) (s : ℝ → Shift m) :
    IntervalLaw d (fun h => X h (s h)) r p a b := by
  let f (h : ℝ) (u : Shift m) := ∫ e, physicalTest p (X h u) (h^d) e ∂uniformBand a b
  have ht := from_shiftNodes (d := d) (f := f)
    (a := ∫ e, r.laplace p e ∂uniformBand a b) hh s
  have he := hc.limit hab p s
  simp only [physical_eq] at he
  have hv := he.add ht
  simp only [f, sub_add_cancel, zero_add] at hv
  exact hv

theorem rational_sections_iff_mesh (hb : ∀ s : ℝ → Shift m, BoundedMass d (fun h => X h (s h)))
    (hc : RoundsTo d X X) :
    (∀ s : ℝ → Shift m, RationalLaw d (fun h => X h (s h)) r) ↔
      ∀ a b : ℚ, a < b → ∀ p : tests, ShiftMeshLaw d X r p.val a b := by
  constructor
  · intro ht a b hab p
    exact shiftMeshLaw_of_sections fun s => ht s a b hab p.val
  intro ht s a b hab p
  obtain ⟨R,_,hR⟩ := p.exists_radius
  obtain ⟨n,hn⟩ := exists_nat_gt R
  have hp : p.Supported n := fun z hz => hR z (hn.trans hz)
  refine interval_law_dense (by exact_mod_cast hab) (hb s) p hp fun δ hδ => ?_
  obtain ⟨q,hq,hs,hh⟩ := (Test.countable_supported n).choose_spec.2 p hp δ hδ
  have hm : q ∈ tests := mem_iUnion.mpr ⟨n,hq⟩
  exact ⟨q,hs,hh,(ht a b hab ⟨q,hm⟩).interval (by exact_mod_cast hab) hc s⟩

end BerryTabor

