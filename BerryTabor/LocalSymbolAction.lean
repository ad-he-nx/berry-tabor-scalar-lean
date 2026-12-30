module

public import BerryTabor.TransportAction
public import BerryTabor.CanonicalCompressions

@[expose] public section


/-!
# From a compact local left symbol to the actual energy columns

Test the operator in one source chart before any angular sampling or
matrix products. The compact left symbol need only agree microlocally,
with an error of the indicated finite order on the input oscillations.
The output amplitude is obtained by the exact left action integral.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Atom
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open IntegralActions PhaseShift Polar
open scoped ContDiff
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n N : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {D : Set (E d)} {tube : Set (E d) → Set X}
    {B : Cross.Partition m J d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    (T : Atom B P D tube)

def changeColumn (c : T.W.Column) : Atom B P D tube := {T with C := c}

def initial (h : ℝ) (I : E d) := T.U.insert (vector T.G.smooth T.C.smooth T.C.compact T.t h I)

/-- A finite-order local symbol estimate, prior to choosing any twist.
The remainder is measured on the physical manifold. -/
structure SymbolAction (N : ℕ) where
  b : Left.Data d → ℂ
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  residual : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ I : E d,
    ∀ v : E d → ℂ, ∀ hv : MemLp v 2 volume,
    (∀ x, Left.action b h x (state T.G.S T.t T.C.a h I) = v x) →
    ‖value (P h) (T.initial h I) -
      T.U.insert (columnScale d T.t h • hv.toLp v)‖ ≤ K * h^N

namespace SymbolAction
variable {T} (s : T.SymbolAction N)

def target : T.W.Column := (T.C.image s.smooth s.compact).choose

theorem image : T.C.Image s.target s.b := (T.C.image s.smooth s.compact).choose_spec

theorem trace (u : E d × E d) : s.target.trace u = s.b (0,T.q u,T.p u) * T.C.trace u :=
  s.image.2 u

theorem columns (θ : Offset d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z : Label d,
      ‖T.second θ h (mFourierLp 2 z) -
        (T.changeColumn s.target).first θ h (mFourierLp 2 z)‖ ≤ K * h^N := by
  obtain ⟨K,hK,hr⟩ := s.residual
  refine ⟨K,hK,?_⟩
  filter_upwards [hr,self_mem_nhdsWithin] with h hh (hp : 0 < h) z
  rw [first,ContinuousLinearMap.comp_apply,Window.Column.A,operator_column _ _ _ _ _ hp]
  rw [← Polar.fourier_apply,second,synth_apply (T.finite_output θ hp),output]
  let I := actionPoint θ h z
  exact hh I _ (state_mem T.G.smooth s.target.smooth s.target.compact T.t h I) (s.image.1 h hp I)

end SymbolAction

theorem local_sum (p : Fin n → Atom B P D tube) (s : ∀ i, (p i).SymbolAction N) (θ : Offset d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z : Label d,
      ‖(∑ i, (p i).second θ) h (mFourierLp 2 z) -
        (∑ i, ((p i).changeColumn (s i).target).first θ) h (mFourierLp 2 z)‖ ≤ K * h^N := by
  choose K hK hr using fun i => (s i).columns θ
  refine ⟨∑ i, K i,Finset.sum_nonneg fun i _ => hK i,?_⟩
  filter_upwards [eventually_all.mpr hr] with h hh z
  simp only [Finset.sum_apply,sum_apply,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hh i z)

end BerryTabor.Canonical.Transport.Atom
