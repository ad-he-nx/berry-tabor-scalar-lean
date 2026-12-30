module

public import BerryTabor.MatchingLocalFourierPoint
public import BerryTabor.MatchingLocalFourierConvolution

@[expose] public section


/-!
# Rapid local operators and their smooth output representatives

Both localization maps include the half-density identification and chart
cutoffs. For this application the remote operator norm is assumed rapid
at all orders on the original smooth columns.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instRapidActionCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instRapidActionProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}


open IntegralActions (coord)
open Stationary (E Amp)
open scoped FourierTransform RealInnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {P : ℝ → Y →ₗ.[ℂ] Y} {q : ℝ → Point d → Angle d → ℂ}
    {I U : Vec d →L[ℂ] Y} {f : SquareCut (Angle d)}

structure RapidAction (P : ℝ → Y →ₗ.[ℂ] Y) (q : ℝ → Point d → Angle d → ℂ)
    (I U : Vec d →L[ℂ] Y) (f : SquareCut (Angle d)) : Prop where
  smooth : ContDiff ℝ ∞ (f.val ∘ project)
  growth : ∃ (p : Point d → ℝ) (D : ℝ), Temperate p ∧ 0 ≤ D ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, AngularBounds p D (q h)
  columns : ∀ N : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∃ R : Vec d →L[ℂ] Y, ‖R‖ ≤ E*h^N ∧
      ∀ n : Label d, (I (mFourierBasis n), U (left (q h) h (plane f n)) +
        R (mFourierBasis n)) ∈ (P h).graph

namespace RapidAction

variable (S : RapidAction P q I U f)

theorem graph (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed) (N : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ R : Vec d →L[ℂ] Y, ‖R‖ ≤ E*h^N ∧
      ∀ u : C(Angle d,ℂ), ContDiff ℝ ∞ (u ∘ project) →
        ∃ z : C(Angle d,ℂ), (I (vector u), U (vector z) + R (vector u)) ∈ (P h).graph ∧
          ∀ t, z t = pointValue (q h) (asComplex f S.smooth * u) h t := by
  obtain ⟨E,hE,he⟩ := S.columns N
  obtain ⟨p,D,hp,hD,hd⟩ := S.growth
  refine ⟨E,hE,?_⟩
  filter_upwards [he,hs,hd,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h he hs ha (hh : 0 < h) (hh' : h < 1)
  obtain ⟨R,hR,hr⟩ := he
  refine ⟨R,hR,fun u hu => ?_⟩
  let w := asComplex f S.smooth * u
  have hw : ContDiff ℝ ∞ (w ∘ project) :=
    (Complex.ofRealCLM.contDiff.comp S.smooth).mul hu
  obtain ⟨z,hz,hz'⟩ := left_value w hw hp hD ha hh hh'.le
  refine ⟨z,?_,hz'⟩
  let x := vector u
  have hx := synthesis x
  have hy := left_sum hp hD ha hh hh'.le f S.smooth x
    (vector_summable hp hh hh'.le u hu)
  have heq := (I.hasSum hx).prodMk ((U.hasSum hy).add (R.hasSum hx))
  rw [← hz,show vector w = f.op volume x from (cut_vector f S.smooth u).symm]
  apply (show IsClosed ((P h).graph : Set (Y × Y)) from hs).mem_of_tendsto heq
  filter_upwards with s
  apply Submodule.sum_mem
  intro n _
  have hmem := (P h).graph.smul_mem (coeff x n) (hr n)
  simp only [Prod.smul_mk,smul_add] at hmem
  simp only [map_smul]
  exact hmem

include S in
theorem polynomial :
    ∃ (m : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t, ∀ k : Label d, ‖q h (latticePoint h k) t‖ ≤ D*freq k^m := by
  obtain ⟨p,D,hp,hD,hd⟩ := S.growth
  obtain ⟨m,C,hC,hc⟩ := hp.lattice_growth
  have h₀ := hp.pos 0
  refine ⟨m,D*C*p 0,by positivity,?_⟩
  filter_upwards [hd,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h ha (hh : 0 < h) (hh' : h < 1)
  intro t k
  have he := hc h hh hh'.le k 0
  have hz : latticePoint (d := d) h 0 = 0 := by ext; simp [latticePoint,Rare.Box.site]
  rw [zero_add,hz] at he
  exact (ha.bound _ _).trans ((mul_le_mul_of_nonneg_left he hD).trans_eq (by ring))

end RapidAction
end BerryTabor.Toroidal.FourierLocal
