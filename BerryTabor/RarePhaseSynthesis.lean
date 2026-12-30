module

public import BerryTabor.RarePhaseEmission

@[expose] public section


/-!
# Synthesis from the physical vectors of a graph

Compact action support gives finitely many incoming frequencies at
each h. A graph identity on the characters extends to all torus
vectors by closedness of the physical operator.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal

variable {d : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {θ : Offset d} {A L : Polar.Map (Angular.Physical d) Y}
    {P : ℝ → Y →ₗ.[ℂ] Y}

theorem finite_points (θ : Offset d) {h : ℝ} (hh : 0 < h)
    {K : Set (Space d)} (hK : IsCompact K) : {n | point θ h n ∈ K}.Finite := by
  let f (x : Space d) := h⁻¹ • x - θ h ()
  have hc : IsCompact (f '' K) := hK.image (by unfold f; fun_prop)
  have hs : ((f '' K) ∩ (lattice d : Set (Space d))).Finite := by
    change ((_ : Set (Space d)) ∩ (lattice d).toAddSubgroup).Finite
    have : DiscreteTopology (lattice d).toAddSubgroup := inferInstanceAs (DiscreteTopology (lattice d))
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hc.isBounded inferInstance
  refine Set.Finite.of_finite_image (f := ((↑) : lattice d → Space d))
    (hs.subset ?_) Subtype.coe_injective.injOn
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨⟨_,hk,by simp [f,point,hh.ne']⟩,k.property⟩

abbrev Columns (Y : Type) (d : ℕ) := ℝ → lattice d → Y

def indices (v : Columns Y d) (h : ℝ) : Finset (lattice d) := by
  classical
  exact if hs : (Function.support (v h)).Finite then hs.toFinset else ∅

def synth (v : Columns Y d) : Polar.Map (Angular.Physical d) Y :=
  fun h => (∑ k ∈ indices v h, (innerSL ℂ (e () k)).smulRight (v h k)).comp
    (identify (torusUnitary d))

theorem synth_apply {v : Columns Y d} {h : ℝ} (hv : (Function.support (v h)).Finite)
    (n : lattice d) : Polar.fourier (synth v) h (e () n) = v h n := by
  classical
  change (∑ k ∈ indices v h, (innerSL ℂ (e () k)).smulRight (v h k))
    ((torusUnitary d) ((torusUnitary d).symm (e () n))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,sum_apply,Finset.sum_eq_single n]
  · simp [ContinuousLinearMap.smulRight_apply]
  · intro k _ hne
    simp [ContinuousLinearMap.smulRight_apply,inner_e,e_apply,hne]
  · intro hn
    have he : v h n = 0 := by
      by_contra h
      exact hn (by simp [indices,hv,h])
    simp [he]

theorem graph_of_columns (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed)
    (hc : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : lattice d,
      (Polar.fourier A h (e () n),Polar.fourier L h (e () n)) ∈ (P h).graph) :
    Polar.Graph P A L := by
  constructor
  filter_upwards [hs,hc] with h hs hc
  intro x
  have hx := (basis Unit (lattice d)).hasSum_repr (torusUnitary d x)
  have he := ((Polar.fourier A h).hasSum hx).prodMk ((Polar.fourier L h).hasSum hx)
  have hv : (Polar.fourier A h (torusUnitary d x),
      Polar.fourier L h (torusUnitary d x)) ∈ (P h).graph := by
    apply (show IsClosed ((P h).graph : Set (Y × Y)) from hs).mem_of_tendsto he
    filter_upwards with s
    apply Submodule.sum_mem
    rintro ⟨_,n⟩ _
    simp only [map_smul]
    exact (P h).graph.smul_mem _ (hc n)
  change (A h ((torusUnitary d).symm (torusUnitary d x)),
    L h ((torusUnitary d).symm (torusUnitary d x))) ∈ _ at hv
  rw [LinearIsometryEquiv.symm_apply_apply] at hv
  obtain ⟨y,hy,hy'⟩ := (P h).mem_graph_iff.mp hv
  change (y : Y) = A h x at hy
  exact ⟨hy ▸ y.property,by simpa only [← hy] using hy'⟩

end BerryTabor.PhaseShift
