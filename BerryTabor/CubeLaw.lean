module

public import BerryTabor.CubeDeleted
public import BerryTabor.CubeLocal
public import BerryTabor.RareCubeData
public import BerryTabor.LocalProposition
public import BerryTabor.MatchingUnitPhase
public import BerryTabor.MatchingUnitProfile

@[expose] public section


/-! # The shifted lattice law without block or spectral assumptions -/
noncomputable section
namespace BerryTabor
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core Principal axis partial₀)
open Rare.Box.UnitGrid (spectrum profile boundedMass phase)

theorem RationalLaw.same_projection {d : ℕ} {X : ℝ → Spectrum} {r s : Profile}
    (h : RationalLaw d X r)
    (he : volume.withDensity (fun x => ENNReal.ofReal (r.r x)) =
      volume.withDensity (fun x => ENNReal.ofReal (s.r x))) : RationalLaw d X s := by
  have ha := (withDensity_eq_iff_of_sigmaFinite r.measurable.ennreal_ofReal.aemeasurable
    s.measurable.ennreal_ofReal.aemeasurable).mp he
  intro a b hab p
  have hi : (∫ e, r.laplace p e ∂uniformBand a b) = ∫ e, s.laplace p e ∂uniformBand a b := by
    refine integral_congr_ae (Measure.ae_smul_measure (ae_restrict_of_ae ?_) _)
    filter_upwards [ha] with e he'
    have h' : r.r e = s.r e := (ENNReal.ofReal_eq_ofReal_iff (r.nonneg e) (s.nonneg e)).mp he'
    simp only [Profile.laplace, Profile.target, h']
  unfold IntervalLaw
  rw [← hi]
  exact h a b hab p

namespace Cube

variable {n : ℕ} (H : Point (n+2) → ℝ) (N : ℕ)

lemma project {f : Point (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Increasing f) :
    (volume.restrict (core 0 1)).map f =
      volume.withDensity fun x => ENNReal.ofReal ((profile f).r x) := by
  apply Rare.Box.UnitGrid.profile_projects (hf.of_le (by simp)) 0
  have ha : Pi.single (0 : Fin (n+2)) (1 : ℝ) = axis (n+2) := by
    ext i
    rw [Pi.single_apply]
    have h : i = 0 ↔ i.val = 0 := Fin.ext_iff
    simp only [axis,h]
  rw [ha]
  exact hp


/-- Almost every perturbation satisfies the simultaneous interval laws
whenever the first partial of the perturbed action is positive on the cube. -/
theorem rational_ae (hH : ContDiff ℝ ∞ H) :
    ∀ᵐ ξ ∂draws (n+2), Increasing (proposed H N ξ) → ∀ s : ℝ → Shift (n+2),
    RationalLaw (n+2) (fun h => spectrum (proposed H N ξ) h (s h))
      (profile (proposed H N ξ)) := by
  classical
  let f := proposed H N
  let X := fun ξ => spectrum (f ξ)
  let good := fun ξ => Increasing (f ξ)
  have he (ξ) (hp : good ξ) : ∃ G : Principal (n+2) (Draw (n+2)), G.F =ᶠ[𝓝 ξ] f :=
    local_principal (smooth H N hH) (joint H N hH) hp
  let r := fun ξ => if h : good ξ then (he ξ h).choose.profile ξ else profile (f ξ)
  have hr (ξ) (hp : good ξ) : r ξ = (he ξ hp).choose.profile ξ := dite_eq_left hp
  have hh (ξ) (hp : good ξ) (s : ℝ → Shift (n+2)) :
      Nonempty (Rare.Scale.Family (fun h => (exposure H N h (s h)).realized ξ) (r ξ) n) := by
    rw [hr ξ hp]
    exact ⟨(data_local H N _ ξ (he ξ hp).choose_spec s).data.family⟩
  let G : ShiftedBlocks (draws (n+2)) n good X r :=
    ⟨exposure H N,2*(n+2),1,3^(n+2),zero_lt_one,by positivity,by omega,sizes H N,
      ae_of_all _ fun ξ hg => ⟨rounds H N hH ξ,hh ξ hg⟩⟩
  filter_upwards [G.rational] with ξ hξ
  intro hp s
  apply (hξ hp s (boundedMass (f ξ) s)).same_projection
  rw [hr ξ hp,← project (smooth H N hH ξ) hp]
  exact ((he ξ hp).choose.target ξ).symm.trans
    (congrArg (Measure.map · (volume.restrict (core 0 1))) (he ξ hp).choose_spec.eq_of_nhds)


theorem local_ae (hH : ContDiff ℝ ∞ H) :
    ∀ᵐ ξ ∂draws (n+2), Increasing (proposed H N ξ) →
      ∀ p : Test, ∀ w : ℝ → ℝ, Integrable w → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u : Shift (n+2),
      |(∫ e, w e * physicalTest p (spectrum (proposed H N ξ) h u) (h^(n+2)) e) -
        ∫ e, w e * (profile (proposed H N ξ)).laplace p e| < ε := by
  filter_upwards [rational_ae H N hH] with ξ hξ
  intro hp p w hw ε hε
  simp only [← Real.dist_eq]
  exact uniform_of_sections (f := fun h u =>
    ∫ e, w e * physicalTest p (spectrum (proposed H N ξ) h u) (h^(n+2)) e)
      (fun s => Reference.signed (hξ hp s) p hw) hε

def Limit {d : ℕ} (f : Point d → ℝ) (hf : Continuous f) :=
  ∀ s : ℝ → Shift d,
    Tendsto (fun h => (phase f hf).law (spectrum f h (s h)) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

theorem weak_ae (hH : ContDiff ℝ ∞ H) :
    ∀ᵐ ξ ∂draws (n+2), Increasing (proposed H N ξ) →
      Limit (proposed H N ξ) (smooth H N hH ξ).continuous := by
  filter_upwards [rational_ae H N hH] with ξ hξ
  exact fun hp s => Rare.Box.UnitGrid.poisson (by omega) _
    (project (smooth H N hH ξ) hp) s (hξ hp s)

/-- If the original action is strictly increasing, there is no condition on
the outcome. The conclusion is simultaneous for all h-dependent shifts. -/
theorem weak (hH : ContDiff ℝ ∞ H) (hp : Increasing H) :
    ∀ᶠ N in atTop, ∀ᵐ ξ ∂draws (n+2),
      Limit (proposed H N ξ) (smooth H N hH ξ).continuous := by
  filter_upwards [principal hH hp] with N hN
  obtain ⟨G,he⟩ := hN
  filter_upwards [weak_ae H N hH] with ξ hξ
  apply hξ
  rw [← he]
  exact fun x hx => G.m_pos.trans_le (G.lower ξ x hx)

end Cube
end BerryTabor

