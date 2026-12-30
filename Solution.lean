module

public import BerryTabor

@[expose] public section
noncomputable section
namespace BerryTabor
open Set Filter Topology MeasureTheory Manifold Stationary IntegralActions Toroidal
open scoped ContDiff RealInnerProductSpace ENNReal

/-- The L² exponent is the natural number two. -/
theorem exponent_two : Nat.AtLeastTwo 2 := ⟨by decide⟩
attribute [local instance] exponent_two

namespace Canonical.Unity
namespace CotangentAtlas
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    (P : CotangentAtlas m d X I) [MeasurableSpace X]
/-- Phase volume is Lebesgue measure in each cotangent chart. -/
def NormalizedVolume (μ : Measure X) : Prop :=
  ∀ i, ∀ U ⊆ P.domain i, MeasurableSet U → μ U = volume (P.read i '' U)
end CotangentAtlas
namespace TorusCover
variable {M : Type} [MeasurableSpace M]
/-- A family of possibly unbounded operators on configuration L². -/
abbrev QuantumFamily (m : Measure M) := ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m
end TorusCover
end Canonical.Unity

namespace Bilinear
open Real
open Complex hiding exp continuous_exp
/-- The oscillatory factor exp(2πis/h). -/
def scalarPhase (h : ℝ) (s : ℝ) := cexp (I * π * (2*s) / h)
end Bilinear

namespace Canonical.Transport.Plane
namespace Tail
open scoped FourierTransform
variable {d : ℕ}
/-- Fourier integrand for the left quantization with momentum h times the frequency. -/
def leftIntegrand (a : E d × E d → ℂ) (h : ℝ) (u : Amp d) (x t : E d) :=
  (𝓕 u) t * (a (x,h • t) * Bilinear.scalarPhase 1 (∑ i, t i * x i))
/-- Action of the left symbol on a Schwartz function. -/
def leftAction (a : E d × E d → ℂ) (h : ℝ) (u : Amp d) (x : E d) := ∫ t, leftIntegrand a h u x t
end Tail
end Canonical.Transport.Plane

/-- Normalized Lebesgue measure on an interval of positive length. -/
def uniformInterval (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((b-a)⁻¹) • (volume.restrict (Icc a b))

section
variable {a b u v c : ℝ}
/-- The law of the whole unfolded spectrum for an origin uniform on [u,v]. -/
def originLaw (F : ℝ → ℝ) (hu : u < v) (P : Spectrum) (ε : ℝ) :
    ProbabilityMeasure Counting :=
  ProbabilityMeasure.map (⟨uniformInterval u v, by
    constructor
    have hpos := sub_pos.mpr hu
    rw [uniformInterval, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]⟩ :
      ProbabilityMeasure ℝ) (Counting.translate P F ε)
/-- Use the Weyl scale for both the levels and the uniformly sampled origin. -/
def weylProcess (F : ℝ → ℝ) (hac : a < c) (P : Spectrum) (d : ℕ) (h : ℝ) :
    ProbabilityMeasure Counting :=
  if hh : 0 < h then
    originLaw (fun x => (h^d)⁻¹ * F x)
      (mul_lt_mul_of_pos_left hac (inv_pos.mpr (pow_pos hh d))) P 1
  else originLaw F hac P (h^d)
end
section
variable {X Y : Type} [MeasurableSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
/-- Existence of full band enumerations and the Poisson limit for every such enumeration and every subinterval of origins. -/
def PoissonPrediction (μ : Measure X) (W : Set X) (H : X → ℝ)
    (Q : ℝ → Y →ₗ.[ℂ] Y) (d : ℕ) :=
  ∀ a c : ℝ, a ≤ c → H ⁻¹' Icc a c ⊆ W → 0 < μ (H ⁻¹' Icc a c) →
    let F := phaseSublevel μ H
    F a < F c ∧
    (∃ Z : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q h) (Icc a c) (Z h)) ∧
    ∀ Z : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q h) (Icc a c) (Z h)) →
      ∀ v w (hvw : v < w), F a ≤ v → w ≤ F c →
        Tendsto (fun h => weylProcess F hvw (Z h) d h)
          (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)
end

namespace Canonical.Unity.TorusCover
variable {M X : Type} [MeasurableSpace M] {m : Measure M} [MeasurableSpace X]
/-- Weyl count and exponential gap tail in every eligible band. -/
def GapStatistics (μ : Measure X) (W : Set X) (f : X → ℝ) (q : QuantumFamily m) (d : ℕ) :=
  ∀ a b : ℝ, a ≤ b → f ⁻¹' Icc a b ⊆ W → 0 < μ (f ⁻¹' Icc a b) →
    ∀ Z : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (q h) (Icc a b) (Z h)) →
      let F := phaseSublevel μ f
      Tendsto (fun h : ℝ => h^d * (Z h).size) (𝓝[>] 0) (𝓝 (F b - F a)) ∧
      ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun h : ℝ => Gap.consecutive (Z h) F (h^d) t)
          (𝓝[>] 0) (𝓝 (Real.exp (-t)))
end Canonical.Unity.TorusCover

namespace Canonical.Unity
open Transport TorusCover
section
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}

/-- On all pairs of nested cutoffs, the operator on localized tests agrees
with the same left symbol up to a rapidly decreasing kernel. The insertion
J is specified almost everywhere on every L² input by the reciprocal
half-density, extended by zero off the chart. -/
def PhysicalKernel (P : CotangentAtlas m d X I) (i : I)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (a : ℝ → PhasePoint d → ℂ) :=
  ∃ J : Lp ℂ 2 (volume : Measure (E d)) → Lp ℂ 2 m,
    (∀ u, ∀ᵐ x ∂m, J u x = ((P.chart i).wInv x : ℂ) * u ((P.chart i).e x)) ∧
  ∀ ρ χ : Plane.Cut (E d), tsupport χ.val ⊆ (P.chart i).e.target →
    (∀ x ∈ tsupport ρ.val, χ.val =ᶠ[𝓝 x] 1) →
    ∃ R : ℝ → M × E d → ℂ,
      (∀ s : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∀ x : M, ∀ y ∈ tsupport ρ.val, ‖R h (x,y)‖ ≤ D * h^s) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, Measurable (R h) ∧
        ∀ u : Amp d, tsupport (u : E d → ℂ) ⊆ tsupport ρ.val →
          ∃ (hi : MemLp (Plane.Tail.leftAction (outputSymbol χ a h) h u) 2 volume)
            (v : (q h).domain),
            (v : Lp ℂ 2 m) = J (u.toLp 2) ∧
            ∀ᵐ x ∂m, (q h v - J (hi.toLp _)) x =
              ∫ y in tsupport ρ.val, R h (x,y) * u y

/-- Eventual self-adjointness and one full classical symbol per chart with
the specified principal Hamiltonian and prescribed lower coefficients. -/
structure ClassicalRule.Physical (C : ClassicalRule P) (f : X → ℝ) (q : QuantumFamily m) : Prop where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)
  local_symbol : ∀ i, ∃ a r, C.ClassicalExpansion i f a r ∧ PhysicalKernel P i q a

/-- The a.e. half-density formula determines exactly the library insertion. -/
theorem physicalKernel_iff [BorelSpace M] (P : CotangentAtlas m d X I) (i : I)
    (q : QuantumFamily m) (a : ℝ → PhasePoint d → ℂ) :
    PhysicalKernel P i q a ↔ Coefficients.KernelTest P i q a := by
  let L : Lp ℂ 2 (volume : Measure (E d)) → Lp ℂ 2 m := fun u => (P.raw i).insert u
  have hL : ∀ u, ∀ᵐ x ∂m, L u x = ((P.chart i).wInv x : ℂ) * u ((P.chart i).e x) := by
    intro u
    filter_upwards [(P.raw i).insert_apply u] with x hx
    change L u x = ((1 : ℝ) : ℂ) * (((P.chart i).wInv x : ℂ) * u ((P.chart i).e x)) at hx
    simpa only [Complex.ofReal_one, one_mul] using hx
  constructor
  · rintro ⟨J,hJ,hk⟩
    have e : J = L := by
      funext u
      apply Lp.ext
      filter_upwards [hJ u, hL u] with x hx hy
      exact hx.trans hy.symm
    subst J
    exact hk
  · exact fun h => ⟨L,hL,h⟩

theorem physical_iff [BorelSpace M] {C : ClassicalRule P} {f : X → ℝ} {q : QuantumFamily m} :
    C.Physical f q ↔ C.Realizes f q := by
  constructor
  · intro h
    refine ⟨h.self,fun i => ?_⟩
    obtain ⟨a,r,he,hk⟩ := h.local_symbol i
    exact ⟨a,r,he,(physicalKernel_iff P i q a).mp hk⟩
  · intro h
    refine ⟨h.self,fun i => ?_⟩
    obtain ⟨a,r,he,hk⟩ := h.local_symbol i
    exact ⟨a,r,he,(physicalKernel_iff P i q a).mpr hk⟩

end

/-! ## The scalar theorem -/

/-- Each measured position atlas supplies smooth cotangent coordinates
and a unique phase measure in those coordinates. -/
theorem cotangent_model {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [CompactSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E d) ∞ M]
    (F : PositionAtlas m d I) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (Space (d+d)) X)
      (_ : MeasurableSpace X) (P : CotangentAtlas m d X I) (μ : Measure X),
      IsManifold 𝓘(ℝ,Space (d+d)) ∞ X ∧ SecondCountableTopology X ∧
      T2Space X ∧ BorelSpace X ∧ P.chart = F.chart ∧ P.Smooth (d+d) ∧
      P.NormalizedVolume μ ∧ ∀ ν, P.NormalizedVolume ν → ν = μ := by
  exact ⟨F.Phase, inferInstance, inferInstance, inferInstance, F.cotangent, F.phaseVolume,
    inferInstance, inferInstance, inferInstance, inferInstance, rfl, F.smooth, F.measured,
    fun _ => F.measure_unique⟩

/-- Theorem 1 for full classical symbols. For any saturated full-volume
torus cover of the window and any prescribed smooth coefficient rule,
one compactly supported law in U works for all translates. For each
background the exceptional set is null simultaneously over all eligible
operators, energy bands, choices of origin interval and spectral labels. -/
theorem scalar_classical {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    [IsManifold 𝓘(ℝ,Space ((n+2)+(n+2))) ∞ X] [SecondCountableTopology X]
    [T2Space X] [BorelSpace X] [CompactSpace M] [BorelSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,E (n+2)) ∞ M] (h : P.Smooth ((n+2)+(n+2))) (hv : P.NormalizedVolume μ)
    (T : TorusCover μ W P ι) (C : ClassicalRule P)
    (ho : IsOpen W) (hw : W.Nonempty) (hc : IsCompact (closure W))
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : X → ℝ, T.SmoothInvariant f →
        ∀ᵐ v ∂(ν : Measure T.Variation),
          let H := f + v.val
          HasCompactSupport v.val ∧ T.SmoothInvariant H ∧ T.Regular H ∧
          (∀ i, ContDiffOn ℝ ∞ (T.profile H i) (T.Domain i) ∧
            (∀ x ∈ range (T.A i).phase, H x = T.profile H i ((T.A i).action x)) ∧
            ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile H i) y).det ≠ 0) ∧
          (∀ S : Set ℝ, MeasurableSet S → volume S = 0 →
            μ ((H ⁻¹' S) ∩ W) = 0) ∧
          ∀ q : QuantumFamily m, C.Physical H q →
            PoissonPrediction μ W H q (n+2) ∧ GapStatistics μ W H q (n+2) := by
  let : Nonempty X := hw.to_subtype.map Subtype.val
  let : Nonempty T.Index := T.nonempty (CotangentAtlas.PhaseVolume.positive h hv ho hw).ne'
  obtain ⟨B,-,hp,ht⟩ := T.prevalent h hv C.truncate
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := ht U hU
  refine ⟨ν,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh ⟨f,hf⟩] with v hv'
  obtain ⟨hr,hd,hq⟩ := hp _ hv'
  have hi := v.add_invariant hf
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) v.mem.2,hi,hr,
    fun i => ⟨profile_smooth h hi i,fun _ hx => profile_eq hi hx,hd i⟩,
    fun _ => T.energy_null h hv hi hr,
    fun q ha => hq q (physical_iff.mp ha).finite.joint⟩

/-- Corollary 2. When the original Hamiltonian reaches the interior of
a fixed band contained over W, the perturbed band remains eligible almost
surely, its count diverges and both statistical limits hold. -/
theorem scalar_classical_band {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    [IsManifold 𝓘(ℝ,Space ((n+2)+(n+2))) ∞ X] [SecondCountableTopology X]
    [T2Space X] [BorelSpace X] [CompactSpace M] [BorelSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,E (n+2)) ∞ M] (h : P.Smooth ((n+2)+(n+2))) (hv : P.NormalizedVolume μ)
    (T : TorusCover μ W P ι) (C : ClassicalRule P)
    (ho : IsOpen W) (hw : W.Nonempty) (hc : IsCompact (closure W))
    (Q : (X → ℝ) → QuantumFamily m)
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) {a b : ℝ} (f : X → ℝ)
    (hf : T.SmoothInvariant f) (hs : f ⁻¹' Icc a b ⊆ W)
    (hx : ∃ x, a < f x ∧ f x < b)
    (ha : ∀ v ∈ U, C.Physical (f + v.val) (Q (f + v.val))) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ᵐ v ∂(ν : Measure T.Variation),
        let H := f + v.val
        let G := phaseSublevel μ H
        H ⁻¹' Icc a b ⊆ W ∧ 0 < μ (H ⁻¹' Icc a b) ∧ G a < G b ∧
        (∃ Z : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q H h) (Icc a b) (Z h)) ∧
        ∀ Z : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q H h) (Icc a b) (Z h)) →
          Tendsto (fun h => (Z h).size) (𝓝[>] 0) atTop ∧
          Tendsto (fun h => h^(n+2) * (Z h).size) (𝓝[>] 0) (𝓝 (G b - G a)) ∧
          (∀ u w (huw : u < w), G a ≤ u → w ≤ G b →
            Tendsto (fun h => weylProcess G huw (Z h) (n+2) h)
              (𝓝[>] 0) (𝓝 Poisson.unitLaw)) ∧
          ∀ t : ℝ, 0 ≤ t →
            Tendsto (fun h => Gap.consecutive (Z h) G (h^(n+2)) t)
              (𝓝[>] 0) (𝓝 (Real.exp (-t))) := by
  obtain ⟨D,hD,hn,hD'⟩ := Variation.common_inside T hf.1.continuous isOpen_Ioo
    (show ∃ x, f x ∈ Ioo a b from hx)
  have hc' := Variation.confined T ho hc hf.1.continuous isClosed_Icc hs
  have hp := CotangentAtlas.PhaseVolume.positive h hv hD hn
  obtain ⟨ν,K,hK,hs',hm,hh⟩ :=
    scalar_classical h hv T C ho hw hc _ (inter_mem hU (hc'.and hD'))
  obtain ⟨x,hl,hr⟩ := hx
  have hab := (hl.trans hr).le
  refine ⟨ν,K,hK,hs'.trans inter_subset_left,hm,?_⟩
  filter_upwards [hm,hh f hf] with v hk ht
  obtain ⟨hu,hw',hd⟩ := hs' hk
  have hpos := hp.trans_le (measure_mono (hd.trans (preimage_mono Ioo_subset_Icc_self)))
  obtain ⟨-, -,-,-,-,hq⟩ := ht
  obtain ⟨hP,hS⟩ := hq (Q (f + v.val)) (ha v hu)
  obtain ⟨hg,hz,hp'⟩ := hP a b hab hw' hpos
  refine ⟨hw',hpos,hg,hz,fun Z hZ => ?_⟩
  obtain ⟨hc'',hgaps⟩ := hS a b hab hw' hpos Z hZ
  exact ⟨PositionAtlas.size_unbounded (by omega) (sub_pos.mpr hg) hc'',hc'',hp' Z hZ,hgaps⟩

end Canonical.Unity
end BerryTabor

/-! ## Proposition 3. Character sectors of torus Fourier multipliers -/
namespace BerryTabor.Annular
attribute [local instance] BerryTabor.exponent_two
open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ContDiff Classical

abbrev Point (d : ℕ) := Fin d → ℝ
variable {d N : ℕ}

def kinetic (p : Point d) : ℝ := ∑ i, (p i)^2

/-- Smooth perturbations vanishing off the open annulus, with the
subspace topology of uniform convergence of all derivatives on compacts. -/
abbrev Changes (d : ℕ) := {v : Probe.Variation (Point d) //
  ∀ x, kinetic x ∉ Ioo 1 4 → v.val x = 0}
local instance smoothMeasurable : MeasurableSpace (Probe.Variation (Point d)) := borel _
local instance smoothZero : Zero (Changes d) :=
  ⟨⟨⟨fun _ => 0, contDiff_const⟩, fun _ _ => rfl⟩⟩
local instance smoothAdd : Add (Changes d) :=
  ⟨fun u v => ⟨⟨u.val.val + v.val.val, u.val.smooth.add v.val.smooth⟩, fun x hx => by
    change u.val.val x + v.val.val x = 0
    rw [u.property x hx, v.property x hx, zero_add]⟩⟩

/-- A common Borel set with compact transverse probability measures
in arbitrarily small neighborhoods of zero. -/
def Prevalent (P : Changes d → Prop) : Prop :=
  ∃ A : Set (Changes d), MeasurableSet A ∧ (∀ v ∈ A, P v) ∧
    ∀ U ∈ 𝓝 (0 : Changes d), ∃ (μ : ProbabilityMeasure (Changes d)) (K : Set (Changes d)),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ w ∂(μ : Measure (Changes d)), w ∈ K) ∧
      ∀ v : Changes d, ∀ᵐ w ∂(μ : Measure (Changes d)), v + w ∈ A

local instance circleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance circleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  AddCircle.instIsAddHaarMeasureRealHaarAddCircle

attribute [local instance] circleHaar
theorem complexTopology : IsTopologicalAddGroup ℂ := inferInstance
attribute [local instance] complexTopology

abbrev Group (d N : ℕ) := Fin d → ZMod N
abbrev Space (d : ℕ) := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))

/-- The orthonormal Fourier basis of the unit torus. -/
def modes (d : ℕ) : HilbertBasis (Fin d → ℤ) ℂ (Space d) := mFourierBasis

/-- The eigenvalue equation in Fourier coefficients, intersected with the
character condition for actual translations by g/N on Haar L². -/
def eigensector [NeZero N] (χ : AddChar (Group d N) ℂ)
    (H : Point d → ℝ) (u : Point d) (h r : ℝ) : Submodule ℂ (Space d) :=
  Submodule.span ℂ {f : Space d |
    (∀ k : Fin d → ℤ, inner ℂ (modes d k) ((r : ℂ) • f) =
      (H (fun i => h * ((k i : ℝ) + u i)) : ℂ) * inner ℂ (modes d k) f) ∧
    ∀ g : Group d N,
      let y : UnitAddTorus (Fin d) := fun i => ZMod.toAddCircle (g i)
      Lp.compMeasurePreservingₗᵢ (p := 2) ℂ _ (measurePreserving_add_left volume y) f = χ g • f}

/-- Near zero, each band eigenvalue occurs with its full sector multiplicity. -/
def Levels [NeZero N] (χ : AddChar (Group d N) ℂ) (H : Point d → ℝ)
    (θ : ℝ → Point d) (a b : ℝ) (Y : ℝ → Spectrum) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, (∀ i, (Y h).level i ∈ Icc a b) ∧ ∀ r ∈ Icc a b,
    (Y h).multiplicity r = Module.finrank ℂ ↥(eigensector χ H (θ h) h r)

open Matching Batch

/-- The subspace in the statement is the intersection of the character
space with the eigenspace on the maximal domain of the Fourier multiplier. -/
private theorem eigensector_eq [NeZero N] (χ : AddChar (Group d N) ℂ)
    (H : Point d → ℝ) (u : Point d) (h r : ℝ) :
    eigensector χ H u h r = eigenspace (quantum H u h) r ⊓ Sector.component χ := by
  let a := fun k => H (Rare.Box.site u h k)
  unfold eigensector
  refine Eq.trans ?_ (Submodule.span_eq _)
  apply congrArg (Submodule.span ℂ)
  ext f
  constructor
  · rintro ⟨hc, ht⟩
    have hd : f ∈ (quantum H u h).domain := ⟨(r : ℂ) • f, hc⟩
    refine ⟨⟨hd, coeff_ext mFourierBasis fun k => ?_⟩, ht⟩
    exact (multiplier_coeff mFourierBasis a ⟨f, hd⟩ k).trans (hc k).symm
  · rintro ⟨⟨hd, he⟩, ht⟩
    refine ⟨fun k => ?_, ht⟩
    rw [← he]
    exact multiplier_coeff mFourierBasis a ⟨f, hd⟩ k

private theorem levels_iff [NeZero N] (χ : AddChar (Group d N) ℂ) (H : Point d → ℝ)
    (θ : ℝ → Point d) (a b : ℝ) (Y : ℝ → Spectrum) :
    Levels χ H θ a b Y ↔ Sector.Levels χ (fun _ => H) θ a b Y := by
  have he (h r : ℝ) := congrArg (fun S : Submodule ℂ (Space d) => Module.finrank ℂ ↥S)
    (eigensector_eq χ H (θ h) h r)
  simp only [Levels, he]
  rfl


private theorem sector_finite [NeZero N] (χ : AddChar (Group d N) ℂ) (H : Point d → ℝ)
    (u : Point d) (b : ℝ) (hb : Bornology.IsBounded (H ⁻¹' Iic b))
    (h : ℝ) (hh : 0 < h) (r : ℝ) (hr : r ≤ b) :
    FiniteDimensional ℂ ↥(eigensector χ H u h r) := by
  let a := fun k => H (Rare.Box.site u h k)
  let t := (ambient (H ⁻¹' Iic b) h u).filter fun k => a k = r
  have ht (k) : k ∈ t ↔ a k = r := by
    rw [Finset.mem_filter]
    refine and_iff_right_of_imp fun hk => (mem_ambient hb hh).mpr ?_
    exact le_trans hk.le hr
  have hf : FiniteDimensional ℂ (eigenspace (quantum H u h) r) := by
    erw [eigenspace_eq_span mFourierBasis a _ (multiplier_selfAdjoint _ _)
      (multiplier_dom _ _) (multiplier_eigen _ _) r t ht]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  rw [eigensector_eq]
  exact Submodule.finiteDimensional_of_le inf_le_left

/-- Proposition 3 in dimension d = n+2. One prevalent set works for all finite
translation groups, characters, shifts and interior bands. In each sector the
unfolded process with a uniform full-band origin converges weakly to the unit
Poisson process. The factor 1 / |G| = N^(-d) is already included in F. -/
theorem annular_poisson (n : ℕ) :
    Prevalent (fun v : Changes (n+2) =>
      let H := fun p => kinetic p + v.val.val p
      ∀ N : ℕ, [NeZero N] → ∀ a b : ℝ, 1 < a → a < b → b < 4 →
        let F := fun r => (Fintype.card (Group (n+2) N) : ℝ)⁻¹ * volume.real (H ⁻¹' Iic r)
        ∃ hv : F a < F b, ∀ (χ : AddChar (Group (n+2) N) ℂ) (θ : ℝ → Point (n+2)),
          (∀ h : ℝ, 0 < h → ∀ r ∈ Icc a b, FiniteDimensional ℂ ↥(eigensector χ H (θ h) h r)) ∧
          (∃ Y, Levels χ H θ a b Y) ∧
          ∀ Y, Levels χ H θ a b Y →
            Tendsto (fun h => originLaw F hv (Y h) (h^(n+2)))
              (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)) := by
  obtain ⟨A, hA, hg, ht⟩ := Sector.annular_poisson n
  refine ⟨A, hA, ?_, ht⟩
  intro v hv H N inst a b ha hab hb F
  obtain ⟨hp, hl⟩ := (hg v hv).2 N a b ha hab hb
  refine ⟨mul_lt_mul_of_pos_left hp (Sector.weight_pos (n+2) N), ?_⟩
  intro χ θ
  obtain ⟨⟨Y, hY⟩, hlim⟩ := hl χ θ
  refine ⟨?_, ⟨Y, (levels_iff _ _ _ _ _ _).mpr hY⟩, fun Z hZ =>
    hlim Z ((levels_iff _ _ _ _ _ _).mp hZ)⟩
  intro h hh r hr
  exact sector_finite χ H (θ h) b
    ((Toroidal.Angular.Potential.elliptic v).sublevels b) h hh r hr.2

end BerryTabor.Annular
