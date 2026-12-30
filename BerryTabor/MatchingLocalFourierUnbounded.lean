module

public import BerryTabor.MatchingLocalFourierLift
public import BerryTabor.MatchingLocalFourierCrop
public import BerryTabor.MatchingLocalFourierTruncate

@[expose] public section


/-!
# Unbounded local symbols acting on arbitrary Lagrangian packets

Uniform rapid decay of the high momentum coefficients permits a fixed
compact cutoff in the left symbol. A single smooth output amplitude
therefore works to all orders on the original output patch.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular Stationary
open Rare.Box (Point Label)
open scoped ContDiff RealInnerProductSpace FourierTransform

variable {d : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : E d × Z → ℝ} {a : Left.Params d Z → ℂ}

open IntegralActions (coord)
variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) [IsLocallyFiniteMeasure ν] {b : Left.Data d → ℂ}
    {K : Set (E d)}

def Polynomial (K : Set (E d)) (b : Left.Data d → ℂ) :=
  ∃ (m : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ x ∈ K, ∀ k : Label d, ‖b (h,x,momentum h k)‖ ≤ D*freq k^m

theorem compose_unbounded (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hK : IsCompact K) (hp : Polynomial K b) :
    ∃ c : Left.Params d Z → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      (∀ x ∈ K, ∀ z ξ, (∀ v, fderiv ℝ φ (x,z) (v,0) = ⟪ξ,v⟫) →
        c (0,x,z) = b (0,x,ξ) * a (0,x,z)) ∧
      ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ K, ∀ q : Point d → Angle d → ℂ,
        (∀ ξ, q (coord d ξ) (torus x) = b (h,x,ξ)) →
        ∀ v : C(Angle d,ℂ), ContDiff ℝ ∞ (v ∘ project) →
        ∀ o : Point d, Lift v (Left.packet ν φ a h) o →
        (∀ y : E d, ‖y‖ < r → x+y ∈ cell o) →
        ‖pointValue q v h (torus x) - Left.packet ν φ c h x‖ ≤ C*h^N*(‖v‖+1) := by
  obtain ⟨R,hr,hd⟩ := packet_decay ν hφ ha hca
  obtain ⟨p,hp',hp'',he,h0,herr⟩ := crop hφ hca hb hK R
  obtain ⟨c,hc,hcc,hc0,hs⟩ := compose_torus ν hφ ha hca hp' hp''
  refine ⟨c,hc,hcc,fun x hx z ξ hξ => (hc0 x z ξ hξ).trans (h0 x hx z ξ hξ),?_⟩
  intro r hr' N
  obtain ⟨m,D,hD,hg⟩ := hp
  obtain ⟨B,hB,hb'⟩ := hd (N+(m+decayOrder d))
  obtain ⟨L,hL,hl⟩ := truncate (d := d) N m hr hB hD
  obtain ⟨M,hM,hm⟩ := hs r hr' N
  obtain ⟨F,hF⟩ := hp''.exists_bound_of_continuousOn hp'.continuous.continuousOn
  have hf (y) : ‖p y‖ ≤ max F 0 := by
    by_cases hy : y ∈ tsupport p
    · exact (hF y hy).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hy,norm_zero]
    exact le_max_right _ _
  refine ⟨L+M,add_nonneg hL hM,?_⟩
  filter_upwards [hg,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h hu (hh : 0 < h) (hh' : h < 1)
  intro x hx q hq v hv o hv' hcell
  let q' (ξ : Point d) (_ : Angle d) := p (h,x,(coord d).symm ξ)
  have he' (ξ : E d) : q' (coord d ξ) (torus x) = p (h,x,ξ) := by
    unfold q'
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hu' (k : Label d) : q (latticePoint h k) (torus x) = b (h,x,momentum h k) := by
    simpa only [momentum,ContinuousLinearEquiv.apply_symm_apply] using hq (momentum h k)
  have ht : Summable (pointTerm q' v h (torus x)) := by
    have hz : Summable (fun k => ‖mFourierCoeff v k‖) := by simpa using weighted_series hv 0
    refine Summable.of_norm_bounded (hz.mul_right (max F 0)) ?_
    intro k
    simp only [pointTerm,norm_mul,unit_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
  have hw := hl h hh hh'.le v (hb' h hh v o hv') q q' (torus x) (fun k hk =>
    (hu' k).trans (he h ⟨hh.le,hh'.le⟩ x hx _ hk.le).symm) (fun k => by
      rw [hu' k]
      exact (herr _).trans (hu x hx k)) ht
  have hw' := hm h hh x q' he' v hv (fun y hy =>
    (indicator_of_mem (hcell y hy) _).symm.trans (hv' _).symm)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (pointValue q' v h (torus x)) _).trans
    ((add_le_add hw hw').trans (by
      linarith only [mul_nonneg (show 0 ≤ L*h^N by positivity) (norm_nonneg v)]))

end BerryTabor.Toroidal.FourierLocal
