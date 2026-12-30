module

public import BerryTabor.TransportAssembly
public import BerryTabor.CanonicalGraph
public import BerryTabor.MatrixAssembly

@[expose] public section


/-! # Constructing both physical operators from one family of columns

The input P is an unbounded physical operator.  Its values on the inserted
smooth functions define the second operator.  No map L and no intertwining
identity between bounded operators is supplied.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open IntegralActions PhaseShift
open scoped ContDiff
open Rare.Box (Label)

variable {d n : ℕ} {X M J : Type} [MeasurableSpace M] {μ : Measure M}
    [Fintype J] {D : Set (E d)} {tube : Set (E d) → Set X}
    {B : Cross.Partition μ J d X} {P : ℝ → Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ}

/-- Domain test on ordinary smooth compactly supported functions. -/
def Source.domain (U : Source μ d X) (P : ℝ → Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u : E d → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
    ∀ hu : MemLp u 2 volume, U.insert (hu.toLp u) ∈ (P h).domain

/-- All pieces for an action collar have the same twist. They may use
    different local base coordinates, auxiliary variables and shears. -/
structure Atom (B : Cross.Partition μ J d X) (P : ℝ → Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (D : Set (E d)) (tube : Set (E d) → Set X) where
  U : Source μ d X
  move : ∀ j, U.Transition (B.chart j) (B.physical j)
  dom : U.domain P
  q : E d × E d → E d
  p : E d × E d → E d
  r : E d × E d
  t : ℝ
  G : Patch q p r t
  W : Window G
  C : W.Column
  geometric : ∀ L ⊆ D, IsCompact L → InTube U.physical G L (tube L)

namespace Atom

open Classical in
def value (Q : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (x : Lp ℂ 2 μ) :=
  if hx : x ∈ Q.domain then Q ⟨x,hx⟩ else 0

theorem value_graph {Q : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} {x : Lp ℂ 2 μ} (hx : x ∈ Q.domain) :
    (x,value Q x) ∈ Q.graph := by
  rw [value,dite_eq_left hx]
  exact (LinearPMap.image_iff hx).mp rfl

theorem value_zero (Q : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) : value Q 0 = 0 := by
  have he := (LinearPMap.image_iff Q.domain.zero_mem).mpr (value_graph Q.domain.zero_mem)
  exact he.trans (Q.map_zero)

variable (U : Atom B P D tube)

def first (θ : Offset d) : Polar.Map (Angular.Physical d) (Lp ℂ 2 μ) :=
  fun h => U.U.insert.comp (U.C.A θ h)

def raw (θ : Offset d) : Columns (Lp ℂ 2 μ) d :=
  fun h z => U.U.insert (vectors U.G.smooth U.C.smooth U.C.compact U.t θ h z)

def output (θ : Offset d) : Columns (Lp ℂ 2 μ) d :=
  fun h z => value (P h) (U.raw θ h z)

def second (θ : Offset d) : Polar.Map (Angular.Physical d) (Lp ℂ 2 μ) :=
  synth (U.output θ)

theorem finite_output (θ : Offset d) {h : ℝ} (hh : 0 < h) :
    (Function.support (U.output θ h)).Finite := by
  refine (finite_vectors U.G.smooth U.C.smooth U.C.compact U.t θ hh).subset ?_
  intro z hz
  change _ ≠ 0 at hz ⊢
  intro he
  apply hz
  rw [output,raw,he,map_zero,value_zero]

theorem graph (θ : Offset d) (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed) :
    Polar.Graph P (U.first θ) (U.second θ) := by
  apply graph_of_columns hs
  filter_upwards [U.dom,self_mem_nhdsWithin] with h hd (hh : 0 < h) z
  have hx : Polar.fourier (U.first θ) h (e () z) = U.raw θ h z := by
    change U.U.insert (Polar.fourier (U.C.A θ) h (e () z)) = _
    rw [Window.Column.A,operator,synth_apply (finite_vectors _ _ _ _ _ hh)]
    rfl
  rw [hx,second,synth_apply (U.finite_output θ hh)]
  apply value_graph
  let I := point θ h z
  obtain ⟨hu,hk⟩ := U.C.regular h I
  have hdom := hd _ hu hk (state_mem U.G.smooth U.C.smooth U.C.compact U.t h I)
  change U.U.insert (columnScale d U.t h • rawVector U.G.smooth U.C.smooth U.C.compact U.t h I)
    ∈ (P h).domain
  rw [map_smul]
  exact (P h).domain.smul_mem _ hdom

def restrict (L : Set (E d)) (hl : L ⊆ D) (hc : IsCompact L) : Piece B L (tube L) where
  U := U.U
  move := U.move
  patch := ⟨U.q,U.p,U.r,U.t,U.G,U.W,U.C,U.geometric _ hl hc⟩

theorem assembly (p : Fin n → Atom B P D tube) (θ : Offset d) (N : ℕ)
    (L : Set (E d)) (hl : L ⊆ D) (hc : IsCompact L) :
    FiniteModel B θ (∑ i, (p i).first θ) L (tube L) N :=
  FiniteModel.exact_sum (fun i => (p i).restrict L hl hc) θ N

end Atom
end BerryTabor.Canonical.Transport
