module

public import BerryTabor.DivisionTailVector
public import BerryTabor.DivisionLeftFormula

@[expose] public section


/-! # Exact separation of a classical left symbol and its high-order tail -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter Function
open Canonical.Division
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ β : Spatial d} {ρ : Cut (E d)}

variable {X M : Type} [MeasurableSpace M] {m : Measure M}
    {U : Source m d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {N : ℕ}
    {H : X → ℝ}

namespace Tail

variable {a : E d × E d → ℂ} {K : Set (E d)} {k : ℕ} {C h : ℝ}

def slice (σ : Spatial d) (h : ℝ) (w : E d × E d) := σ.val (h,w)

theorem slice_integrable (hσ : HasTemperateGrowth σ.val) (h : ℝ) (u : Amp d) (x : E d) :
    Integrable (term (slice σ h) h u x) := by
  let g (z : ℝ × E d) := σ.val (h,x,h • z.2) * Bilinear.oscillation 1 ⟪x,z.2⟫
  have ht := (ContinuousLinearMap.snd ℝ ℝ (E d)).hasTemperateGrowth
  have hg : HasTemperateGrowth g :=
    (hσ.comp (Temp.pair (.const h) (Temp.pair (.const x) ((HasTemperateGrowth.const h).smul ht)))).mul
      (Temp.osc (.const x) ht)
  exact Temp.integrable (𝓕 u) hg 0

theorem action_split (hσ : HasTemperateGrowth σ.val)
    (ha : Estimate (a - slice σ h) K k C) (hh : ‖h‖ ≤ 1) (u : Amp d) :
    action a h u = σ.left h u + action (a - slice σ h) h u := by
  ext1 x
  change (∫ t, term a h u x t) =
    (∫ t, term (slice σ h) h u x t) + (∫ t, term (a-slice σ h) h u x t)
  rw [← integral_add (slice_integrable hσ h u x) (ha.term_integrable hh u x)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [term,Pi.sub_apply]
  ring

theorem acts_split (hσ : HasTemperateGrowth σ.val)
    (ha : Estimate (a - slice σ h) K k C) (hh : ‖h‖ ≤ 1) (hk : IsCompact K)
    (u : Amp d) (r : Lp ℂ 2 m) (hi : MemLp (action a h u) 2 volume)
    (he : (U.insert (u.toLp 2), U.insert (hi.toLp _) + r) ∈ (P h).graph) :
    Acts U P σ h u (U.insert (ha.vector hh hk u) + r) := by
  have hs : σ.left h u = action a h u - action (a - slice σ h) h u := by
    rw [action_split hσ ha hh u,add_sub_cancel_right]
  have hi' : MemLp (σ.left h u) 2 volume := hs.symm ▸ hi.sub (ha.action_mem hh u hk)
  have ht : hi'.toLp _ + ha.vector hh hk u = hi.toLp _ := by
    apply Lp.ext
    filter_upwards [hi'.coeFn_toLp,hi.coeFn_toLp,ha.vector_ae hh hk u,
      Lp.coeFn_add (hi'.toLp _) (ha.vector hh hk u)] with x hw hx hy hz
    rw [hz,Pi.add_apply,hw,hy,hx,action_split hσ ha hh u,Pi.add_apply]
  refine ⟨hi',?_⟩
  rwa [← add_assoc,← map_add,ht]

end Tail
end BerryTabor.Canonical.Transport.Plane
