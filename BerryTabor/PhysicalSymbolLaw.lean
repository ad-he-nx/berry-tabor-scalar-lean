module

public import BerryTabor.JetField
public import BerryTabor.JetChart

@[expose] public section


/-!
# Ordinary finite-order differential rules on a cotangent chart

The input consists of h, position, momentum and the derivatives of the
principal Hamiltonian in position and momentum. Each derivative in the
output jet costs at most one additional derivative in the input.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Angular
open Transport Division
open scoped ContDiff
variable {d n k : ℕ}

abbrev PhasePoint (d : ℕ) := E d × E d

structure SymbolLaw (d k : ℕ) where
  val : Left.Data d × Division.Field.Data (PhasePoint d) k → ℂ
  smooth : ContDiff ℝ ∞ val

namespace SymbolLaw
variable (G : SymbolLaw d k) {u v : PhasePoint d → ℝ} {w : PhasePoint d}

def read (u : PhasePoint d → ℝ) (z : Left.Data d) : ℂ :=
  G.val (z,Division.Field.field k u z.2)

theorem regular (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (G.read u) :=
  G.smooth.comp (contDiff_id.prodMk ((Division.Field.smooth hu).comp contDiff_snd))

theorem eventual (h : u =ᶠ[𝓝 w] v) :
    G.read u =ᶠ[𝓝 ((0:ℝ),w)] G.read v := by
  filter_upwards [continuous_snd.continuousAt.eventually (Division.Field.eventual (k := k) h)]
    with z hz
  exact congrArg (fun r => G.val (z,r)) hz

theorem flat (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : Flat (n+k) (u-v) w) : Flat n (G.read u - G.read v) (0,w) := by
  have := Division.Field.finite (E := PhasePoint d) (k := k)
  have he := Division.Field.flat h hu hv
  have hf := (Division.Field.smooth (k := k) hu).comp (contDiff_snd (E := ℝ))
  have hg := (Division.Field.smooth (k := k) hv).comp (contDiff_snd (E := ℝ))
  have ht : Flat n ((Division.Field.field k u - Division.Field.field k v) ∘
      (Prod.snd : Left.Data d → PhasePoint d)) (0,w) :=
    he.comp ((Division.Field.smooth hu).sub (Division.Field.smooth hv)) contDiff_snd
  exact Flat.substitute (f := Division.Field.field k u ∘ Prod.snd)
    (g := Division.Field.field k v ∘ Prod.snd) ht hf hg G.smooth

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem family {a : V × PhasePoint d → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun w : V × Left.Data d => G.read (Morse.slice a w.1) w.2) :=
  G.smooth.comp (contDiff_snd.prodMk
    ((Division.Field.family ha).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))

end SymbolLaw
end BerryTabor.Canonical.Unity
