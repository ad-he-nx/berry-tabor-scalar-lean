module

public import BerryTabor.MatchingDiagonal
public import BerryTabor.MatchingPhysical
public import BerryTabor.MatchingCharts
public import BerryTabor.MatchingGram
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section


/-!
# An exact action quantization on a flat torus

Trivialize the twist and put the shift in the symbol. In the chosen
integer basis of L an action m corresponds to the ordinary Fourier mode
with those coordinates. We construct the self-adjoint operator on L²
with Haar probability measure. Its band readout counts genuine eigenspace
multiplicities. For compact disjoint subregions the chart labels give
exact eigenmodes and a normal form with zero remainder.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter
open scoped Topology Function

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev TorusSpace (ι : Type) [Fintype ι] := Lp ℂ 2 (volume : Measure (UnitAddTorus ι))

variable {V ι : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} (b : Module.Basis ι ℤ L)

/-- Reindex the Fourier basis by the action lattice. -/
def torusBasis : HilbertBasis L ℂ (TorusSpace ι) :=
  HilbertBasis.mk (UnitAddTorus.mFourierBasis.orthonormal.comp b.equivFun b.equivFun.injective)
    (by rw [b.equivFun.surjective.range_comp, HilbertBasis.dense_span])

omit [InnerProductSpace ℝ V] in
theorem torusBasis_apply (m : L) :
    torusBasis b m = UnitAddTorus.mFourierLp 2 (b.equivFun m) := by
  simp [torusBasis]

variable (θ : ℝ → V) (H : ℝ → V → ℝ)

/-- The maximal real spectral multiplier, including lower-order dependence on h. -/
def torusOperator (h : ℝ) : TorusSpace ι →ₗ.[ℂ] TorusSpace ι :=
  multiplier (torusBasis b) (fun m => H h (site L h (θ h) m))

theorem torus_selfAdjoint (h : ℝ) : IsSelfAdjoint (torusOperator b θ H h) :=
  multiplier_selfAdjoint _ _

theorem torus_eigen (h : ℝ) (m : L) :
    ∃ hm : torusBasis b m ∈ (torusOperator b θ H h).domain,
      torusOperator b θ H h ⟨torusBasis b m, hm⟩ =
        (H h (site L h (θ h) m) : ℂ) • torusBasis b m :=
  ⟨multiplier_dom _ _ m, multiplier_eigen _ _ m⟩

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (J : Set ℝ)

open scoped Classical in
/-- Each physical level in the band occurs precisely as many times in
the readout as the dimension of its full eigenspace. -/
theorem torus_multiplicity {h : ℝ} (hh : 0 < h) (hb : Bornology.IsBounded (H h ⁻¹' J))
    {r : ℝ} (hr : r ∈ J) :
    Module.finrank ℂ (eigenspace (torusOperator b θ H h) r) =
      ((gridBand L θ H J h).labels.filter (fun m => H h (site L h (θ h) m) = r)).card := by
  apply multiplier_finrank
  intro m
  erw [Finset.mem_filter]
  exact and_iff_right_of_imp fun hm =>
    ((gridBand L θ H J h).mem m).mpr (by
      rw [gridBand_window L θ H J hh hb]
      change H h (site L h (θ h) m) ∈ J
      rwa [hm])

/-- Exact orthogonality implies the Gram tolerance at every h. -/
theorem gram_exact {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : I → E} (hv : Orthonormal ℂ v) :
    ‖ContinuousLinearMap.id ℂ _ - gramOperator v‖ ≤ 3 / 4 := by
  classical
  refine (gram_error_of_entries v (ε := 0) le_rfl ?_).trans (by norm_num)
  intro i j
  rw [orthonormal_iff_ite.mp hv, sub_self, norm_zero]

/-- At each positive h an exact subfamily of the torus modes has a normal
form with no off-diagonal coefficients and no remainder. -/
def torusNormalForm {Y : Type} {h D M C δ : ℝ} {d : ℕ} {X : Spectrum}
    (p : Atlas L X.Label Y h D M C) (f : X.Label ↪ L)
    (he : ∀ i, X.level i = H h (site L h (θ h) (f i)))
    (hi : ∀ i y, |X.level i - y| ≤ h ^ (d + 1) → y ∈ (gridBand L θ H J h).J) :
    NormalForm d X (gridBand L θ H J h) p δ 0 1 0 where
  interior i _ := hi i
  E := TorusSpace ι
  P := torusOperator b θ H h
  selfAdjoint := torus_selfAdjoint _ _ _ _
  basis := torusBasis b
  dom := multiplier_dom _ _
  eigen := multiplier_eigen _ _
  v i := ⟨torusBasis b (f i.val), multiplier_dom _ _ _⟩
  gram := gram_exact ((torusBasis b).orthonormal.comp (fun i : ↥(p.keep d δ) => f i.val)
    (f.injective.comp Subtype.val_injective))
  F := TorusSpace ι
  e i k := torusBasis b (f i.val + k)
  U _ := LinearMap.id
  a _ _ := 0
  rem _ := 0
  modes _ _ := ((torusBasis b).orthonormal.norm_eq_one _).le
  bounded _ _ := by simp
  transfer _ := by simp
  expansion i := by
    change multiplier (torusBasis b) (fun m => H h (site L h (θ h) m)) _ = _
    erw [multiplier_eigen]
    simp only [he, add_zero, zero_smul, tsum_zero, LinearMap.id_apply]
  support _ _ hne := (hne rfl).elim
  decay _ _ := by simp
  remainder _ := by simp

include b in
/-- All labels, with zero deletion, can be matched on exact torus charts. -/
theorem torus_certifies {h : ℝ} {d : ℕ} {X : Spectrum}
    (f : X.Label ↪ L) (he : ∀ i, X.level i = H h (site L h (θ h) (f i)))
    (hi : ∀ i y, |X.level i - y| ≤ h ^ (d + 1) → y ∈ (gridBand L θ H J h).J) :
    CertifiedSites X (gridBand L θ H J h) Finset.univ (h ^ (d + 1)) (0 * h ^ (3 * d + 4)) := by
  let B := torusBasis b
  let P := torusOperator b θ H h
  let I := ↥(Finset.univ : Finset X.Label)
  let v : I → P.domain := fun i => ⟨B (f i.val), multiplier_dom _ _ _⟩
  refine ⟨fun i _ => hi i, ⟨Quasimodes.mk (TorusSpace ι) P
    (torus_selfAdjoint b θ H h) B (multiplier_dom _ _) (multiplier_eigen _ _)
      ?_ v ?_ ?_⟩⟩
  · intro i
    apply (gridBand L θ H J h).labels.finite_toSet.subset
    intro k hk
    exact ((gridBand L θ H J h).mem k).mpr (hi i.val _ hk)
  · exact gram_exact (B.orthonormal.comp (fun i : I => f i.val)
      (f.injective.comp Subtype.val_injective))
  · intro i
    change ‖multiplier B (fun m => H h (site L h (θ h) m)) ⟨B (f i.val), _⟩ -
        (X.level i.val : ℂ) • B (f i.val)‖ ≤ _
    erw [multiplier_eigen, he, sub_self, norm_zero, zero_mul]

namespace Charts

variable {Y : Type} [Fintype Y] [MeasurableSpace V] {μ : Measure V} {D M C : ℝ}
    (p : Charts V Y μ D M C)

/-- The chart family samples one Hamiltonian on one common action lattice. -/
def torusSpectrum (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (θ : ℝ → V) (H : ℝ → V → ℝ) (h : ℝ) : Spectrum :=
  p.spectrum L (fun h _ => θ h) (fun h _ => H h) h

/-- Pairwise disjointness of regions is exactly what makes the global
Fourier label injective. -/
def torusLabels (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (θ : ℝ → V) (H : ℝ → V → ℝ) (hd : Pairwise (Disjoint on p.region))
    {h : ℝ} (hh : 0 < h) : (p.torusSpectrum L θ H h).Label ↪ L where
  toFun i := i.2.val
  inj' := by
    rintro ⟨j, x⟩ ⟨k, y⟩ he
    change x.val = y.val at he
    have hjk : j = k := by
      by_contra hn
      have hx := (mem_grid L hh.ne' (θ := θ h) (p.compact j).isBounded x.val).mp x.property
      have hy := (mem_grid L hh.ne' (θ := θ h) (p.compact k).isBounded y.val).mp y.property
      rw [he] at hx
      exact Set.disjoint_left.mp (hd hn) hx hy
    subst k
    exact congrArg (Sigma.mk j) (Subtype.ext he)

variable [BorelSpace V] [μ.IsAddHaarMeasure]

include b in
/-- SiteData for diagonal torus quantization. No frequency cutoff, Gram
input, spectral counting hypothesis for the model or quasimode estimate
is required here. -/
theorem torus_sites (hd : Pairwise (Disjoint on p.region))
    (hc : Continuous (Function.uncurry H))
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, Bornology.IsBounded (H h ⁻¹' J))
    (hi : ∀ j, MapsTo (H 0) (p.region j) (interior J))
    {mass ε : ℝ} (hε : 0 ≤ ε) (hcover : mass - p.mass L ≤ ε) :
    Nonempty (SiteData (Module.finrank ℝ V) (p.torusSpectrum L θ H)
      (gridBand L θ H J) mass ε) := by
  refine ⟨⟨p.mass L, 0, fun _ => Finset.univ, p.weyl L _ _, hcover, ?_, ?_⟩⟩
  · exact Eventually.of_forall fun h => by simpa [Spectrum.size] using hε
  · have hin := p.interior_all L (fun h _ => θ h) (fun h _ => H h) (Module.finrank ℝ V)
      (fun _ => hc) hi
    filter_upwards [hin, hb, self_mem_nhdsWithin] with h hh hbd hpos
    exact torus_certifies b θ H J (p.torusLabels L θ H hd hpos) (fun _ => rfl)
      (by rw [gridBand_window L θ H J hpos hbd]; exact hh)

end Charts

end BerryTabor.Matching
