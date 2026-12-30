module

public import BerryTabor.UnityApproximate
public import BerryTabor.DivisionWindowReading

@[expose] public section


/-!
# Reading localized characters up to a common bounded error

On the entire Fourier basis the same pullback of the same operator
error occurs. This fact allows us to sum the localized columns.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Transport Angular Division Toroidal.FourierLocal Function
open Rare.Box (Point)
open scoped ContDiff
variable {d n k N : ℕ}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {r δ : ℝ} {a : ℝ → PhasePoint d → ℂ}

attribute [local instance] Coordinate.instDivCircle Coordinate.instDivProb
variable {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {H : X → ℝ} {σ : Plane.Spatial d}

open UnitAddTorus
open scoped RealInnerProductSpace
variable {b : ℕ} [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : P.Smooth b) (hv : P.PhaseVolume μ)

namespace Tile
variable {T : Tile P} {g : ℝ → Rare.Box.Point d → Angle d → ℂ}
open Rare.Box (Label)


omit [BorelSpace M] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem pre_basis (T : Tile P) (n : Label d) :
    T.pre (mFourierBasis n) = (T.ρ.wave (FourierLocal.momentum 1 n)).toLp 2 := by
  apply Lp.ext
  rw [coe_mFourierBasis]
  filter_upwards [T.pre_ae (coeFn_mFourierLp 2 n),
    (T.ρ.wave (FourierLocal.momentum 1 n)).coeFn_toLp (p := 2) (by norm_num)] with x hx he
  rw [hx,he,Plane.Cut.wave_eq,character,Bilinear.oscillation]
  congr 2
  push_cast
  ring

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem read_wave {t : ℝ} {R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m}
    (he : Plane.LocalEquation (P.raw W.i) Q W.ρ t (a t) R) (s : E d) :
    ∃ v : (Q t).domain, (v : Lp ℂ 2 m) = (P.raw W.i).insert ((W.ρ.wave s).toLp 2) ∧
    ∀ᵐ x ∂volume, x ∈ tsupport W.ρ.val →
      (P.chart W.i).forward.pull (Q t v - R ((W.ρ.wave s).toLp 2)) x =
      Plane.Tail.action (a t) t (W.ρ.wave s) x := by
  let u := W.ρ.wave s
  obtain ⟨hl,hh⟩ := he u (W.ρ.wave_support s)
  obtain ⟨v,hv',hw⟩ := (Q t).mem_graph_iff.mp hh
  refine ⟨v,hv',?_⟩
  have ht : Q t v - R ((W.ρ.wave s).toLp 2) = (P.raw W.i).insert (hl.toLp _) :=
    sub_eq_iff_eq_add.mpr hw
  rw [ht]
  filter_upwards [P.read_raw W.i (hl.toLp _),hl.coeFn_toLp] with x hx hx'
  intro hu
  exact (hx (W.outer (W.inner hu))).trans hx'

theorem read_column {t : ℝ} {R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m}
    (he : Plane.LocalEquation (P.raw T.i) Q T.ρ t (a t) R) (n : Label d) :
    ∃ v : (Q t).domain, (v : Lp ℂ 2 m) = T.insert h hv (mFourierBasis n) ∧
    ∀ᵐ y ∂volume, y ∈ (T.coordinate h hv).domain →
      (T.coordinate h hv).pull (Q t v - R (T.pre (mFourierBasis n))) y =
      Plane.Tail.action (a t) t (T.ρ.wave (FourierLocal.momentum 1 n)) (rep T.o y) := by
  obtain ⟨v,hu,hw⟩ := read_wave (W := T.toChartWindow) (a := a) he
    (FourierLocal.momentum 1 n)
  refine ⟨v,hu.trans (T.insert_basis h hv n).symm,?_⟩
  rw [T.pre_basis]
  refine T.output h hv _ ?_
  filter_upwards [hw] with x hx
  intro hu
  exact hx (T.supported (subset_closure hu))

theorem read_error {t : ℝ} {R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m}
    (he : Plane.LocalEquation (P.raw T.i) Q T.ρ t (a t) R)
    (hp : ∀ ξ x, x ∈ T.V → T.toChartWindow.convolved a t ξ x =
      g t (coord d ξ) (torus x)) :
    (T.coordinate h hv).CharactersApprox (T.insert h hv) (Q t) t (g t)
      ((T.coordinate h hv).pull.comp (R.comp T.pre)) := by
  intro n
  obtain ⟨v,hv',hw⟩ := read_column (T := T) h hv he n
  refine ⟨v,hv',?_⟩
  let B := (T.coordinate h hv).pull
  let z := R (T.pre (mFourierBasis n))
  rw [map_sub] at hw
  filter_upwards [hw,Lp.coeFn_sub (B (Q t v)) (B z),coeFn_mFourierLp 2 n] with y hy hy' hn
  intro hu
  have ht : (B (Q t v) - B z) y =
      Plane.Tail.action (a t) t (T.toChartWindow.ρ.wave (FourierLocal.momentum 1 n))
        (rep T.o y) := hy hu
  rw [hy',Pi.sub_apply,ChartWindow.convolved_wave (W := T.toChartWindow),
    hp _ _ (T.rep_mem_iff.mpr hu),Coordinate.wave_coset,Coordinate.momentum_lattice,
    torus_rep] at ht
  change B (Q t v) y =
      g t (latticePoint t n) y * (mFourierBasis n : Vec d) y + B z y
  rw [coe_mFourierBasis,hn]
  exact sub_eq_iff_eq_add.mp ht

theorem approximate [NeZero d] (e : T.toChartWindow.Localized Q H N σ a)
    (hp : Coordinate.PeriodicOn T.V (T.toChartWindow.convolved a) g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u : ℝ in 𝓝[>] 0,
      ∃ R : Vec d →L[ℂ] Vec d, ‖R‖ ≤ u*C ∧
        (T.coordinate h hv).CharactersApprox (T.insert h hv) (Q u) u (g u) R := by
  obtain ⟨K,j,D,hK,hD,he⟩ := e.equation
  let B := (T.coordinate h hv).pull
  refine ⟨‖B‖*D*‖T.pre‖,by positivity,?_⟩
  filter_upwards [he,hp,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with t hh ht (hu : 0 < t) (hl : t < 1)
  obtain ⟨R,-,hr,hg⟩ := hh
  refine ⟨_,?_,read_error h hv hg ht⟩
  have hz : t^(N+d) ≤ t := by
    have hu' := NeZero.pos d
    simpa only [pow_one] using pow_le_pow_of_le_one hu.le hl.le (show 1 ≤ N+d by omega)
  have hc := hr.trans (mul_le_mul_of_nonneg_left hz hD)
  exact (B.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left
    ((R.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
    (norm_nonneg _)).trans_eq (by ring))

end Tile
end BerryTabor.Canonical.Unity
