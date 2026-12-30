module

public import BerryTabor.ChangeDensityExact
public import BerryTabor.RareCriticalLocal

@[expose] public section


/-!
# Compact, smooth physical output with a prescribed support and exact density

The parameter neighbourhood can be required to lie in the domain of
a subsequent change of angular variables. The integral equality then
holds on the whole parameter space at every positive time.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
open PhaseBridge (Parameter residual local_pull oscillation)
variable {d : ℕ} {q p Q P : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator Q P a s) (F : E d → E d)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem exact_physical_density (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S)
    (ha : SamePrimitive G H) (τ : Parameter d Z →L[ℝ] ℝ)
    {V : Set (Parameter d Z)} (hV : V ∈ 𝓝 0) :
    ∃ B ∈ 𝓝 ((0 : Parameter d Z),center q Q P s a),
    ∃ σ : Fin (d+d) → ℝ, (∀ i, σ i = -1 ∨ σ i = 1) ∧
    (∑ i, σ i = Inertia.projectionIndex q p t a - Inertia.projectionIndex Q P s a) ∧
    ∃ (ρ : Parameter d Z → ℝ) (W : Set (Parameter d Z)), W ∈ 𝓝 0 ∧
    (∀ u ∈ W, 0 < ρ u ∧ ContDiffAt ℝ ∞ ρ u ∧
      Ratio q p Q P F s t (G.z (project q p t a + u.1)) (ρ u)) ∧
    ∀ A : Parameter d Z × (E d × E d) → ℂ, tsupport A ⊆ B → ContDiff ℝ ∞ A →
    ∃ b : Parameter d Z → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ V ∩ W ∧
      (∀ u ∈ W, τ u = 0 → b u = ρ u • A (u,point G Q P s u.1)) ∧
      ∀ u, ∀ I : E d, 0 < τ u →
        physical G H F (Morse.slice A u) u.1 I (τ u) =
          prefactor (width σ (τ u)) * (b u * oscillation (τ u) (residual G u.1 I)) := by
  obtain ⟨D,hD,U,hU,σ,ρ,hσ,hsig,hρ,hE⟩ := exact_local_density G H F Z hf hs ha τ
  obtain ⟨B,hB,hA⟩ := local_pull (rebase_left G (Z := Z) Q P s)
    (rebase_smooth G H) (retract_continuous G H) hD
  have he : rebase G (Z := Z) Q P s 0 = (0,center q Q P s a) := by
    change ((0 : Parameter d Z), point G Q P s 0 + Bilinear.split d 0) = _
    rw [point_zero,map_zero,add_zero]
  rw [he] at hB
  obtain ⟨χ,hχ,hc,hi,h1⟩ := Critical.smooth_mask (isCompact_singleton (x := (0 : Parameter d Z)))
    (U := U ∩ V) (by intro x hx; rw [mem_singleton_iff.mp hx]; exact inter_mem hU hV)
  have hc' : χ =ᶠ[𝓝 0] 1 := h1 _ rfl
  have hB' : {x : Parameter d Z × (E d × E d) | χ x.1 = 1} ∈
      𝓝 (0,center q Q P s a) := by
    have hp : Tendsto (@Prod.fst (Parameter d Z) (E d × E d)) (𝓝 (0,center q Q P s a)) (𝓝 0) :=
      continuous_fst.continuousAt.tendsto
    exact hp.eventually hc'
  refine ⟨_,inter_mem hB hB',σ,hσ,hsig,ρ,U,hU,hρ,fun A hsub hd => ?_⟩
  obtain ⟨hf',hi',ha'⟩ := hA A (hsub.trans inter_subset_left) hd
  obtain ⟨b,hb,h0,herr⟩ := hE _ hf' hi' ha'
  refine ⟨χ • b,hχ.smul hb,hc.smul_right,?_,?_,?_⟩
  · exact (tsupport_smul_subset_left _ _).trans (hi.trans (by rw [inter_comm]))
  · intro u hu heq
    rw [Pi.smul_apply',h0 u hu heq]
    change χ u • (ρ u • A (rebase G (Z := Z) Q P s (u,0))) = _
    simp only [rebase,map_zero,add_zero]
    by_cases hχu : χ u = 1
    · rw [hχu,one_smul]
    have hz : A (u,point G Q P s u.1) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx => hχu (hsub hx).2)
    rw [hz,smul_zero,smul_zero]
  intro u I ht
  rw [Pi.smul_apply']
  by_cases hh : χ u = 1
  · have hm : u ∈ U := (hi (subset_closure (show u ∈ Function.support χ from
      (show χ u ≠ 0 by rw [hh]; norm_num)))).1
    rw [hh,one_smul,← rebase_integral G H F A u I (τ u)]
    exact herr u hm I ht
  have hz : Morse.slice A u = 0 := by
    ext x
    exact image_eq_zero_of_notMem_tsupport (f := A) (x := (u,x)) (fun hx => hh (hsub hx).2)
  have hz' : physical G H F (Morse.slice A u) u.1 I (τ u) = 0 := by simp [hz,physical]
  by_cases hm : u ∈ U
  · have hx := herr u hm I ht
    rw [rebase_integral,hz'] at hx
    rw [hz',Complex.real_smul,mul_assoc, mul_left_comm _ (χ u : ℂ),← hx,mul_zero]
  have hχ0 : χ u = 0 := image_eq_zero_of_notMem_tsupport fun hx => hm (hi hx).1
  rw [hz',hχ0,zero_smul,zero_mul,mul_zero]

end BerryTabor.Canonical.Transport
