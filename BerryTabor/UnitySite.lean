module

public import BerryTabor.UnityWeight

@[expose] public section


/-!
# Small angular windows on the cover

Each local phase patch can be restricted so that two fixed patches
meet along at most one deck translation. This permits reading one
Fourier cell for either column in the product.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}

open FourierLocal

def nearBox (v : E d) := {u : E d | ∀ i, |u i - v i| < 1 / 5}

theorem nearBox_open (v : E d) : IsOpen (nearBox v) := by
  rw [nearBox,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem nearBox_mem (v : E d) : v ∈ nearBox v := fun i => by simp

def origin (v : E d) : Rare.Box.Point d := fun i => v i - 1 / 2

theorem nearBox_cell (v : E d) : nearBox v ⊆ interior (cell (origin v)) := by
  apply interior_maximal _ (nearBox_open v)
  intro x hx i
  have hh := abs_lt.mp (hx i)
  unfold origin
  constructor <;> linarith

structure Site (c : C.Choice) (S : C.Primitive) where
  chart : Calibration.Configurations.Chart c S
  narrow : ∀ x ∈ chart.piece.source, x.1 ∈ nearBox chart.a.val.1
  W : Window chart.piece.patch

theorem site_at (c : C.Choice) (S : C.Primitive) (x : Cover D) :
    ∃ A : Site c S, A.chart.a = x := by
  obtain ⟨i,hi⟩ := C.covers (projectBase x)
  obtain ⟨t,⟨P⟩⟩ := (pieces c S hi).exists
  have hz := P.patch.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [P.patch.source.self_of_nhds] at hz
  have hn := hz.eventually (continuous_fst.continuousAt.eventually
    ((nearBox_open x.val.1).eventually_mem (nearBox_mem x.val.1)))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp ((P.patch.opened.eventually_mem P.patch.center).and hn)
  let G : Patch (C.q i) (C.p i) x.val t :=
    ⟨P.patch.toGenerator,P.patch.smooth,U,ho,hu,fun _ hy => P.patch.good _ (hU hy).1⟩
  let L : Calibration.Configurations.Piece c S i x t := ⟨G,fun _ hy => P.aligned _ (hU hy).1,
    fun _ hy => P.inside _ (hU hy).1,P.fourth,fun _ hy => P.constant _ (hU hy).1,
    P.half,P.smooth,fun _ hy => P.normalization _ (hU hy).1⟩
  refine ⟨⟨⟨i,x,t,L⟩,?_,G.window.some⟩,rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (hU hy).2

namespace Site
variable (A B : Site c S)

def location (x : E d × E d) := focus (C.q A.chart.i) (C.p A.chart.i) A.chart.t x

theorem location_continuous {x : E d × E d} (hx : x ∈ A.chart.piece.source) :
    ContinuousAt A.location x := by
  obtain ⟨u,hu,rfl⟩ := hx
  have hc := (A.chart.piece.patch.good u hu).1.2.1
  exact continuousAt_const.prodMk_nhds
    (hc.1.continuousAt.prodMk_nhds (hc.derivative _).continuousAt)

def region := {x | x ∈ A.chart.piece.source ∧ A.location x ∈ interior A.W.U}

theorem region_near : A.region ∈ 𝓝 A.chart.a.val := by
  have hn := A.chart.piece.source_open.mem_nhds A.chart.piece.mem_source
  exact inter_mem hn ((A.location_continuous A.chart.piece.mem_source)
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr A.W.near)))

def Meets (k : Label d) : Prop :=
  ∃ x : E d × E d, x ∈ A.chart.piece.source ∧ x + (latticeMap d k,0) ∈ B.chart.piece.source

theorem meets_unique {k l : Label d} (hk : A.Meets B k) (hl : A.Meets B l) : k = l := by
  obtain ⟨x,hx,hx'⟩ := hk
  obtain ⟨y,hy,hy'⟩ := hl
  funext j
  have hx₀ := abs_lt.mp (A.narrow _ hx j)
  have hy₀ := abs_lt.mp (A.narrow _ hy j)
  have hx₁ := abs_lt.mp (B.narrow _ hx' j)
  have hy₁ := abs_lt.mp (B.narrow _ hy' j)
  have hv (r : Label d) : latticeMap d r j = (r j : ℝ) := congrFun (integerAction_coord d r) j
  simp only [Prod.fst_add,PiLp.add_apply,hv] at hx₁ hy₁
  have h₁ : k j < l j + 1 := by exact_mod_cast (show (k j : ℝ) < l j + 1 by linarith)
  have h₂ : l j < k j + 1 := by exact_mod_cast (show (l j : ℝ) < k j + 1 by linarith)
  omega

end Site
end BerryTabor.Canonical.Unity
