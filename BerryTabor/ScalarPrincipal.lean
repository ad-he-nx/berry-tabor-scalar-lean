module

public import BerryTabor.ScalarEuclidean

@[expose] public section


/-! # The uniform elliptic estimate is an estimate on the physical Hamiltonian -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Calibration Maslov Maslov.Geometry Transport Angular Division
open scoped Distributions ContDiff
variable {d n k : ℕ} {T : Type*}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I J : Type} {P : CotangentAtlas m d X I} {D O : Set (E d)}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
open Polar (forwardOrder)
open Function
variable {N : ℕ}


namespace Coefficients
variable {C : Coefficients P k N} {f : X → ℝ}
    {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
open Toroidal.FourierLocal


variable {a : ℝ → PhasePoint d → ℂ} {W : ChartWindow P} {r : ℝ}

def Approximates (C : Coefficients P k N) (f : X → ℝ) (W : ChartWindow P)
    (a : ℝ → PhasePoint d → ℂ) :=
  ∃ (K : Set (E d)) (j : ℕ) (B : ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0,
    Plane.Tail.Estimate (a h - fun w => C.polynomial W f (h,w)) K j (B*h^accuracy d)

theorem LocalSymbol.approx (ha : C.LocalSymbol f q W a) : C.Approximates f W a := by
  obtain ⟨K,j,B,-,-,he⟩ := ha
  exact ⟨K,j,B,he.mono fun _ hr => hr.choose_spec.1⟩

omit [BorelSpace M] in
theorem Approximates.limit (ha : C.Approximates f W a) (hg : C.Growth W f)
    (w : PhasePoint d) : Tendsto (fun h => a h w) (𝓝[>] 0) (𝓝 (leading W f w)) := by
  obtain ⟨K,j,B,he⟩ := ha
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun h : ℝ => B*h^accuracy d * (1+‖w.2‖)^j) (𝓝[>] 0) (𝓝 0) := by
    have hn : accuracy d ≠ 0 := by unfold accuracy Polar.loss; omega
    simpa [zero_pow hn] using ((hh.pow (accuracy d)).const_mul B).mul_const ((1+‖w.2‖)^j)
  have he' : Tendsto (fun h => a h w - C.polynomial W f (h,w)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [he] with h hh'
    exact hh'.major w.1 w.2
  have ht' := (C.growth W f hg).1.continuous.continuousAt.tendsto.comp
    (hh.prodMk_nhds (tendsto_const_nhds (x := w)))
  simpa [comp_def,polynomial] using he'.add ht'

omit [BorelSpace M] in
theorem aligned (hb : Bounds W a r) (x ξ : E d) :
    Tendsto (fun h => a h (x,ξ)) (𝓝[>] 0) (𝓝 (a 0 (x,ξ))) := by
  obtain ⟨B,-,he⟩ := hb.remainder 0
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun h : ℝ => h * (B * symbolWeight r (coord d ξ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hh.mul_const (B * symbolWeight r (coord d ξ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [he] with h hh'
  simpa [norm_iteratedFDeriv_zero,coordinates] using hh' 0 le_rfl (coord d ξ) (coord d x)

omit [BorelSpace M] in
theorem Approximates.principal (ha : C.Approximates f W a) (hg : C.Growth W f)
    (hb : Bounds W a r) {x : E d} (hx : x ∈ tsupport W.ρ.val) (ξ : E d) :
    a 0 (x,ξ) = (f (P.physical W.i (x,ξ)) : ℂ) := by
  simpa [leading,W.equal_one hx] using tendsto_nhds_unique (aligned hb x ξ) (ha.limit hg (x,ξ))

theorem LocalSymbol.principal (ha : C.LocalSymbol f q W a) (hg : C.Growth W f)
    (hb : Bounds W a r) {x : E d} (hx : x ∈ tsupport W.ρ.val) (ξ : E d) :
    a 0 (x,ξ) = (f (P.physical W.i (x,ξ)) : ℂ) :=
  ha.approx.principal hg hb hx ξ

end Coefficients
end BerryTabor.Canonical.Unity
