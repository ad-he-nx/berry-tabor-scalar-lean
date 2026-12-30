module

public import BerryTabor.ChangeDensityChart
public import BerryTabor.ChangeDensitySmooth

@[expose] public section


/-!
# Smooth normalized amplitudes in the physical variables

The cutoff and the two half-density factors are independent of the
desired function on the source. The shear and coordinate Jacobians are
evaluated at the common source read from the left-hand projection.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Overlap
open Set Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ} (U : Overlap d)

def scaleDensity := densityFactor U.q U.p U.Q U.P U.F U.s U.t

def safeSet : Set (Data d) :=
  {u | u ∈ U.principalRegion ∧ ContDiffAt ℝ ∞ U.readSource u ∧
    ContDiffAt ℝ ∞ U.scaleDensity (U.readSource u) ∧
    Function.Injective (fderiv ℝ U.F (U.q (U.readSource u)))}

theorem safe_near : U.safeSet ∈ 𝓝 U.base := by
  filter_upwards [U.principal_near,U.readSource_smooth,
    U.readSource_tendsto.eventually (densityFactor_near U.G U.H U.change),
    U.readSource_tendsto.eventually U.change.regular] with u hu hf hd hr
  exact ⟨hu,hf,hd,hr⟩

def amplitude (χ : Data d → ℝ) (g : E d × E d → ℂ) (u : Data d) :=
  χ u • ((U.phaseCorrection:ℂ)⁻¹ *
    (U.scaleDensity (U.readSource u) • g (U.readSource u)))

theorem amplitude_support {χ : Data d → ℝ} (hi : tsupport χ ⊆ U.safeSet)
    (g : E d × E d → ℂ) : tsupport (U.amplitude χ g) ⊆ U.principalRegion := by
  have hh : tsupport (U.amplitude χ g) ⊆ tsupport χ := tsupport_smul_subset_left χ
    (fun u => (U.phaseCorrection:ℂ)⁻¹ * (U.scaleDensity (U.readSource u) • g (U.readSource u)))
  exact fun _ hx => (hi (hh hx)).1

theorem amplitude_smooth {χ : Data d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hi : tsupport χ ⊆ U.safeSet) {g : E d × E d → ℂ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (U.amplitude χ g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases hu : u ∈ tsupport χ
  · obtain ⟨_,hr,hd,_⟩ := hi hu
    exact hχ.contDiffAt.smul (contDiffAt_const.mul
      ((hd.comp u hr).smul (hg.contDiffAt.comp u hr)))
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hu] with v hv
  rw [amplitude,image_eq_zero_of_notMem_tsupport hv,zero_smul]

theorem scale_cancels {x : E d × E d} {m : ℝ}
    (hr : U.G.z (project U.q U.p U.t x) = x)
    (hm : leadingMagnitude U.q U.p U.Q U.P U.F U.s U.t x m)
    {χ : Data d → ℝ} (hi : tsupport χ ⊆ U.safeSet) (g : E d × E d → ℂ) :
    (U.phaseCorrection:ℂ) * (m • U.amplitude χ g (U.diagonalInput x)) =
      χ (U.diagonalInput x) • g x := by
  by_cases hχ : χ (U.diagonalInput x) = 0
  · rw [amplitude,hχ,zero_smul,zero_smul,smul_zero,mul_zero]
  have h := (hi (subset_closure (show U.diagonalInput x ∈ Function.support χ from hχ))).2.2.2
  rw [U.readSource_at,hr] at h
  have he : m * U.scaleDensity x = 1 := density_cancels U.H.pos U.G.pos hm h
  rw [amplitude,U.readSource_at,hr,smul_comm m,← mul_smul_comm,smul_smul,he,one_smul,
    ← mul_smul_comm,mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]

end BerryTabor.Canonical.Transport.Overlap
