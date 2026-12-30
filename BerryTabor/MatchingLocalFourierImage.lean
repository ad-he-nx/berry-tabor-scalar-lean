module

public import BerryTabor.MatchingLocalFourierSynth

@[expose] public section


/-! # Exact graph synthesis with an operator-norm negligible difference -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open Filter Topology MeasureTheory Set
open IntegralActions PhaseShift
open Rare.Box (Point Label)
open scoped _root_.Classical ContDiff

variable {d : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {θ : Offset d} {P : ℝ → Y →ₗ.[ℂ] Y} {u v : Columns Y d}

def graphValue (Q : Y →ₗ.[ℂ] Y) (x : Y) :=
  if h : x ∈ Q.domain then Q ⟨x,h⟩ else 0

theorem graphValue_of_mem {Q : Y →ₗ.[ℂ] Y} {x y : Y} (h : (x,y) ∈ Q.graph) :
    graphValue Q x = y := by
  obtain ⟨z,hx,hy⟩ := Q.mem_graph_iff.mp h
  change (z : Y) = x at hx
  subst x
  rw [graphValue,dite_eq_left z.property]
  exact hy

theorem graph_synthesis (hclosed : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed)
    {K : Set (Space d)} (hK : IsCompact K)
    (hi : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : lattice d,
      point θ h n ∉ K → u h n = 0 ∧ v h n = 0)
    (he : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : lattice d, ∃ y : Y,
      (u h n,y) ∈ (P h).graph ∧ ‖y - v h n‖ ≤ B*h^N) :
    ∃ L, Polar.Graph P (synth u) L ∧ Negligible (L - synth v) := by
  let w : Columns Y d := fun h k => graphValue (P h) (u h k) - v h k
  obtain ⟨C,hC,hc⟩ := point_count θ hK
  have hw : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n, point θ h n ∉ K → w h n = 0 := by
    filter_upwards [hi] with h hh
    intro n hn
    obtain ⟨hu,hv⟩ := hh n hn
    simp only [w,hu,hv,sub_zero]
    exact graphValue_of_mem (P h).graph.zero_mem
  refine ⟨synth v + synth w,graph_of_columns hclosed ?_,?_⟩
  · obtain ⟨_,_,hd⟩ := he 0
    filter_upwards [hi,hw,hd,self_mem_nhdsWithin] with h hi hw hd (hp : 0 < h)
    have hfin := finite_points θ hp hK
    have hu' : (Function.support (u h)).Finite :=
      hfin.subset fun n hn => by_contra (fun he => hn (hi n he).1)
    have hv' : (Function.support (v h)).Finite :=
      hfin.subset fun n hn => by_contra (fun he => hn (hi n he).2)
    have hw' : (Function.support (w h)).Finite :=
      hfin.subset fun n hn => by_contra (fun he => hn (hw n he))
    intro n
    obtain ⟨y,hy,_⟩ := hd n
    change (_, Polar.fourier (synth v) h (e () n) +
      Polar.fourier (synth w) h (e () n)) ∈ _
    rw [synth_apply hu',synth_apply hv',synth_apply hw']
    simp only [w,graphValue_of_mem hy,add_sub_cancel]
    exact hy
  rw [add_sub_cancel_left]
  refine negligible_of_columns hC ?_ (fun N => ?_)
  · filter_upwards [hc,hw] with h hh hw
    obtain ⟨s,hs,hh⟩ := hh
    exact ⟨s,hs,fun n hn => hw n (fun he => hn (hh n he))⟩
  obtain ⟨B,hB,hb⟩ := he N
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with h hh
  intro n
  obtain ⟨y,hy,hy'⟩ := hh n
  simpa only [w,graphValue_of_mem hy] using hy'

end BerryTabor.Toroidal.FourierLocal
