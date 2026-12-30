module

public import BerryTabor.RephaseTilePlace

@[expose] public section


/-! # The local insertion preserves the full physical pairing -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal
attribute [local instance] tileCircle tileProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace Tile
variable (T : Tile P)


theorem place_supported {z : Angle d → ℂ} (hz : ∀ t ∉ T.domain, z t = 0)
    {u : M} (hu : u ∉ T.image) : T.place z u = 0 := by
  by_cases hs : u ∈ (P.chart T.i).e.source
  · by_cases hr : T.ρ.val ((P.chart T.i).e u) = 0
    · simp [place,hr]
    have hc := interior_subset (T.small (T.inner (subset_closure hr)))
    have hh := hz (T.toChart u) (fun ha => hu ⟨hs,(T.mem_domain hc).mp ha⟩)
    simp [place,hh]
  exact T.place_out _ hs

variable [BorelSpace M]
variable [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : P.Smooth b) (hv : P.PhaseVolume μ)

theorem pull_insert (u : Vec d) :
    ∀ᵐ t ∂volume, t ∈ T.domain → (T.coordinate h hv).pull (T.insert h hv u) t = u t := by
  let A := T.coordinate h hv
  filter_upwards [A.pull_apply (T.insert h hv u), A.ae_local
    (T.insert_ae h hv (u := u) Filter.EventuallyEq.rfl)] with t he ht
  intro hd
  have hn : A.amplitude t ≠ 0 := by
    change T.amplitude t ≠ 0
    rw [T.amp_eq hd]
    exact ((P.chart T.i).positive _ (T.target (T.rep_mem_iff.mpr hd))).ne'
  rw [he,ht hn]
  exact T.place_center _ hd

omit [BorelSpace X] in
theorem inserted_support {u : Vec d} {z : Angle d → ℂ}
    (hu : u =ᵐ[volume] z) (hz : ∀ t ∉ T.domain, z t = 0) :
    ∀ᵐ x ∂m, x ∉ T.image → T.insert h hv u x = 0 := by
  filter_upwards [T.insert_ae h hv hu] with x hx
  exact fun hs => hx.trans (T.place_supported hz hs)

theorem local_inner (u v : Lp ℂ 2 m) (hu : ∀ᵐ x ∂m, x ∉ T.image → u x = 0) :
    inner ℂ u v =
      inner ℂ ((T.coordinate h hv).pull u) ((T.coordinate h hv).pull v) := by
  let A := T.coordinate h hv
  rw [L2.inner_def,L2.inner_def]
  have hs : ∀ᵐ x ∂m, x ∉ A.image → inner ℂ (u x) (v x) = 0 := by
    filter_upwards [hu] with x hx
    intro ht
    rw [hx ht,inner_zero_left]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hs,
    ← A.toHalfDensityMap.transfer (L2.integrable_inner (𝕜 := ℂ) u v)]
  apply integral_congr_ae
  filter_upwards [A.pull_apply u,A.pull_apply v] with t hu' hv'
  rw [hu',hv']
  simp only [RCLike.inner_apply',Complex.real_smul,Complex.ofReal_pow,map_mul,Complex.conj_ofReal]
  ring


end Tile
end BerryTabor.Canonical.Unity

