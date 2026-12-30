module

public import BerryTabor.ConcentrationJetCoords
public import BerryTabor.ConcentrationLift
public import BerryTabor.RarePhase
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section


/-!
# Smooth leaf-constant variations in countably many ambient charts

Use a countable cover by Euclidean parametrizations, for instance the
inverses of coordinate charts onto balls after reparametrization. The
ambient charts are independent of the action charts. Smooth functions
are specified in ambient coordinates with agreement on overlaps. Equality
on each leaf and vanishing outside W are closed conditions. Thus one can
work directly on a phase space with no global Euclidean coordinates.
-/

noncomputable section

namespace BerryTabor

open Probe Filter MeasureTheory Set Topology TopologicalSpace
open Rare.Box (Point core)
open Batch (Frame FunctionSpace)
open scoped ContDiff

variable {b d : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {O : ℕ → Set (Point d)} {P : ActionPartition μ W O}

structure PhaseAtlas (P : ActionPartition μ W O) (b : ℕ) where
  chart : ℕ → Point b → X
  cover : ∀ x, ∃ i y, chart i y = x
  rel : X → X → Prop
  refl : ∀ x, rel x x
  opened : ∀ j, IsOpen (O j)
  phase_open : ∀ i j, IsOpen (chart i ⁻¹' P.U j)
  inside : ∀ j, P.U j ⊆ W
  saturated : ∀ j x y, rel x y → (x ∈ P.U j ↔ y ∈ P.U j)
  invariant : ∀ j x y, rel x y → x ∈ P.U j → P.π j x = P.π j y
  coords : ∀ i j, ContDiffOn ℝ ∞ (P.π j ∘ chart i) (chart i ⁻¹' P.U j)
  closed : ∀ i j K, IsCompact K → K ⊆ O j →
    IsClosed (chart i ⁻¹' (P.U j ∩ P.π j ⁻¹' K))
  maps : ∀ j, MapsTo (P.π j) (P.U j) (O j)
  index : ℕ → ℕ
  anchor : ℕ → Point d → Point b
  extension : ∀ j, ∃ V, IsOpen V ∧ closure (O j) ⊆ V ∧ ContDiffOn ℝ ∞ (anchor j) V
  section_mem : ∀ j, MapsTo (chart (index j) ∘ anchor j) (O j) (P.U j)
  right_inv : ∀ j, LeftInvOn (P.π j) (chart (index j) ∘ anchor j) (O j)
  fiber : ∀ j x, x ∈ P.U j → rel x (chart (index j) (anchor j (P.π j x)))

namespace PhaseAtlas

variable (A : PhaseAtlas P b)

instance : SecondCountableTopology (FunctionSpace b) := by
  have : ∀ k : ℕ, FiniteDimensional ℝ (Point b [×k]→L[ℝ] ℝ) := Jet.finite_order b
  exact (IsEmbedding.induced (Variation.jets_injective (E := Point b))).secondCountableTopology

def fixed : AddSubgroup (ℕ → FunctionSpace b) where
  carrier := {u | ∀ i j x y, A.rel (A.chart i x) (A.chart j y) →
    (u i).val x = (u j).val y}
  zero_mem' := fun _ _ _ _ _ => rfl
  add_mem' := fun {_ _} hu hv _ _ _ _ h => congrArg₂ (· + ·) (hu _ _ _ _ h) (hv _ _ _ _ h)
  neg_mem' := fun {_} hu _ _ _ _ h => congrArg Neg.neg (hu _ _ _ _ h)

def probes : AddSubgroup (ℕ → FunctionSpace b) where
  carrier := {v | v ∈ A.fixed ∧ ∀ i x, A.chart i x ∉ W → (v i).val x = 0}
  zero_mem' := ⟨A.fixed.zero_mem,fun _ _ _ => rfl⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨A.fixed.add_mem hu.1 hv.1,fun i x hx => ?_⟩
    change (u i).val x + (v i).val x = 0
    rw [hu.2 i x hx,hv.2 i x hx,zero_add]
  neg_mem' := by
    intro u hu
    refine ⟨A.fixed.neg_mem hu.1,fun i x hx => ?_⟩
    change -(u i).val x = 0
    rw [hu.2 i x hx,neg_zero]

private theorem at_continuous (i : ℕ) (x : Point b) :
    Continuous (fun u : ℕ → FunctionSpace b => (u i).val x) :=
  (Cube.variation_joint b).continuous.comp (f := fun u : ℕ → FunctionSpace b => (u i,x))
    ((continuous_apply i).prodMk continuous_const)

theorem fixed_closed : IsClosed (A.fixed : Set (ℕ → FunctionSpace b)) := by
  have he : (A.fixed : Set (ℕ → FunctionSpace b)) =
      ⋂ (i : ℕ) (j : ℕ) (x : Point b) (y : Point b) (_ : A.rel (A.chart i x) (A.chart j y)),
        {u : ℕ → FunctionSpace b | (u i).val x = (u j).val y} := by
    ext u
    simp only [Set.mem_iInter,mem_ofPred_eq]
    rfl
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun x =>
    isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq (at_continuous i x) (at_continuous j y)

theorem probes_closed : IsClosed (A.probes : Set (ℕ → FunctionSpace b)) := by
  have he : (A.probes : Set (ℕ → FunctionSpace b)) =
      (A.fixed : Set (ℕ → FunctionSpace b)) ∩
        ⋂ (i : ℕ) (x : Point b) (_ : A.chart i x ∉ W),
          {u : ℕ → FunctionSpace b | (u i).val x = 0} := by
    ext u
    simp only [Set.mem_inter_iff,Set.mem_iInter,mem_ofPred_eq]
    rfl
  rw [he]
  exact A.fixed_closed.inter <| isClosed_iInter fun i => isClosed_iInter fun x =>
    isClosed_iInter fun _ => isClosed_eq (at_continuous i x) continuous_const

instance : MetricSpace ↥(A.probes) := by
  let : MetricSpace (ℕ → FunctionSpace b) := PiCountable.metricSpace
  infer_instance

instance : CompleteSpace ↥(A.probes) := A.probes_closed.completeSpace_coe

instance : IsIsometricVAdd ↥(A.probes) ↥(A.probes) := by
  let : MetricSpace (ℕ → FunctionSpace b) := PiCountable.metricSpace
  refine ⟨fun f => isometry_iff_dist_eq.mpr fun g h => ?_⟩
  change dist (f.val + g.val) (f.val + h.val) = dist g.val h.val
  simp only [PiCountable.dist_eq_tsum,Pi.add_apply,dist_add_left]

def shift (u : A.fixed) (v : A.probes) : A.fixed :=
  ⟨u.val + v.val,A.fixed.add_mem u.property v.property.1⟩

theorem shift_continuous (u : A.fixed) : Continuous (A.shift u) :=
  (continuous_const.add continuous_subtype_val).subtype_mk _

def energy (u : A.fixed) (x : X) : ℝ :=
  (u.val (A.cover x).choose).val (A.cover x).choose_spec.choose

theorem energy_chart (u : A.fixed) (i : ℕ) (x : Point b) :
    A.energy u (A.chart i x) = (u.val i).val x := by
  apply u.property
  rw [(A.cover (A.chart i x)).choose_spec.choose_spec]
  exact A.refl _

theorem energy_eq (u : A.fixed) {x y : X} (h : A.rel x y) :
    A.energy u x = A.energy u y := by
  apply u.property
  rw [(A.cover x).choose_spec.choose_spec,(A.cover y).choose_spec.choose_spec]
  exact h

theorem shift_outside (u : A.fixed) (v : A.probes) {x : X} (hx : x ∉ W) :
    A.energy (A.shift u v) x = A.energy u x := by
  obtain ⟨i,y,rfl⟩ := A.cover x
  rw [A.energy_chart,A.energy_chart]
  change (u.val i).val y + (v.val i).val y = _
  rw [v.property.2 i y hx,add_zero]

theorem extended (j : ℕ) :
    ∃ p : Point d → Point b, ContDiff ℝ ∞ p ∧ EqOn p (A.anchor j) (O j) := by
  obtain ⟨V,hV,hv,hf⟩ := A.extension j
  obtain ⟨p,hp,he⟩ := Cube.extend_coordinates hV isClosed_closure hv hf
  exact ⟨p,hp,he.mono subset_closure⟩

def read (j : ℕ) (u : A.fixed) :=
  Cube.pullAction (A.extended j).choose_spec.1 (u.val (A.index j))

theorem read_value (j : ℕ) (u : A.fixed) {x : Point d} (hx : x ∈ O j) :
    (A.read j u).val x = (u.val (A.index j)).val (A.anchor j x) :=
  congrArg (u.val (A.index j)).val ((A.extended j).choose_spec.2 hx)

theorem read_continuous (j : ℕ) : Continuous (A.read j) :=
  (Cube.pullAction_continuous (A.extended j).choose_spec.1).comp
    ((continuous_apply (A.index j)).comp continuous_subtype_val)

theorem extended_probe (j : ℕ) (K : Set (Point d)) (hK : IsCompact K) (hk : K ⊆ O j) :
    ∃ B : Cube.supported K → A.probes, Continuous B ∧
      ∀ v i x, ((B v).val i).val x =
        (P.U j).indicator (v.val.val ∘ P.π j) (A.chart i x) := by
  choose B hB he using fun i =>
    Cube.add_chart (K := K) (A.phase_open i j) (A.coords i j) (A.closed i j K hK hk)
  have he' (v : Cube.supported K) (i x) : (B i v).val x =
      (P.U j).indicator (v.val.val ∘ P.π j) (A.chart i x) := by
    rw [he]
    by_cases h : A.chart i x ∈ P.U j
    · rw [indicator_of_mem (show x ∈ A.chart i ⁻¹' P.U j from h),indicator_of_mem h]; rfl
    rw [indicator_of_notMem (show x ∉ A.chart i ⁻¹' P.U j from h),indicator_of_notMem h]
  have hh (v) : (fun i => B i v) ∈ A.probes := by
    constructor
    · intro l m x y h
      rw [he',he']
      by_cases hx : A.chart l x ∈ P.U j
      · rw [indicator_of_mem hx,indicator_of_mem ((A.saturated j _ _ h).mp hx),
          Function.comp_apply,Function.comp_apply,A.invariant _ _ _ h hx]
      rw [indicator_of_notMem hx,indicator_of_notMem (mt (A.saturated j _ _ h).mpr hx)]
    intro l x hx
    rw [he',indicator_of_notMem (mt (@A.inside j _) hx)]
  exact ⟨fun v => ⟨fun i => B i v,hh v⟩,(continuous_pi hB).subtype_mk _,he'⟩

def atlas : ActionAtlas A.shift d where
  O := O
  opened := A.opened
  read := A.read
  obs j := (A.read_continuous j).measurable
  add u v w := Subtype.ext (add_assoc u.val v.val w.val).symm
  lift j K hK hk := (A.extended_probe j K hK hk).choose
  cont j K hK hk := (A.extended_probe j K hK hk).choose_spec.1
  zero j K hK hk := by
    refine Subtype.ext (funext fun i => Cube.variation_eq (funext fun x => ?_))
    rw [(A.extended_probe j K hK hk).choose_spec.2]
    by_cases h : A.chart i x ∈ P.U j
    · rw [indicator_of_mem h]; rfl
    rw [indicator_of_notMem h]; rfl
  same j K hK hk v u x hx := by
    rw [A.read_value _ _ hx,A.read_value _ _ hx]
    change _ + (((A.extended_probe j K hK hk).choose v).val (A.index j)).val (A.anchor j x) = _
    have hs : A.chart (A.index j) (A.anchor j x) ∈ P.U j := A.section_mem j hx
    have hr : P.π j (A.chart (A.index j) (A.anchor j x)) = x := A.right_inv j hx
    rw [(A.extended_probe j K hK hk).choose_spec.2,indicator_of_mem hs,Function.comp_apply,hr]
  other j K hK hk v u i hi x hx := by
    rw [A.read_value _ _ hx,A.read_value _ _ hx]
    change _ + (((A.extended_probe j K hK hk).choose v).val (A.index i)).val (A.anchor i x) = _
    have hn : A.chart (A.index i) (A.anchor i x) ∉ P.U j :=
      Set.disjoint_left.mp (P.disjoint hi) (A.section_mem i hx)
    rw [(A.extended_probe j K hK hk).choose_spec.2,indicator_of_notMem hn,add_zero]

theorem energy_action (u : A.fixed) (j : ℕ) (x : X) (hx : x ∈ P.U j) :
    A.energy u x = (A.atlas.read j u).val (P.π j x) := by
  rw [A.energy_eq u (A.fiber j x hx),A.energy_chart]
  exact (A.read_value j u (A.maps j hx)).symm

end PhaseAtlas
end BerryTabor

