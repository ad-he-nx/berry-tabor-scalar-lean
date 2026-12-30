module

public import BerryTabor.ConcentrationWeylQuant
public import BerryTabor.MatchingWaveSpectrum

@[expose] public section


/-!
# Weyl count for the scalar toroidal calculus

Only a positive truncation order is needed. The principal part acts
diagonally on the full integer Fourier basis. Neither a smooth trace
asymptotic nor a separate counting hypothesis is used.
-/

noncomputable section

namespace BerryTabor.Weyl

open Symbol Filter MeasureTheory Set Topology IntegralActions Toroidal
open Rare.Box (Point Label site)

variable {d K : ℕ} {a b δ : ℝ} {H : Point d → ℝ} {S : ℝ → SpectralBand}
    {θ : ℝ → Unit → Space d}
    {p : ℕ → Modes Unit (Space d) (lattice d)}
    {Q : Family (Op Unit (lattice d))}

theorem toroidal (hc : Continuous H) (hab : a < b)
    (hac : (volume.restrict (H ⁻¹' Icc a b)).map H ≪ volume)
    (hδ : 0 < δ) (hB : Bornology.IsBounded (H ⁻¹' Icc (a-δ) (b+δ)))
    (hK : 0 < K) (hp : Represents θ K Q p)
    (h₀ : p 0 = Symbol.principal (fun _ x => H (coord d x)) (lattice d))
    (hsa : ∀ h, IsSelfAdjoint (Q h))
    (hJ : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc a b)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, Reads (Q h) (S h)) :
    Weyl d (fun h => (S h).read) (volume.real (H ⁻¹' Icc a b)) := by
  refine operator hc hab hac hδ hB (fun h => coord d (θ h ())) (fourierBasis d)
    (vanishes (leading hK hp)) hJ ?_
  filter_upwards [hs] with h hh
  obtain ⟨w,hw⟩ := hh
  refine ⟨{
    P := (Q h).toPMap ⊤
    self := Model.selfAdjoint_full (hsa h)
    basis := w
    dom := fun _ => Submodule.mem_top
    eigenDom := fun _ => Submodule.mem_top
    reference := ?_
    eigen := hw }⟩
  intro i
  have hn := hp.nice 0
  rw [h₀] at hn
  change Q h (fourierBasis d i) =
    (H (site (coord d (θ h ())) h i) : ℂ) • fourierBasis d i +
      (Q h - quant θ h (p 0)) (fourierBasis d i)
  rw [fourierBasis_apply,sub_apply,h₀,principal_diag θ hn,site_lattice,add_sub_cancel]


theorem compact_band
    (hn : Nice (Symbol.principal (fun _ : Unit => fun x => H (coord d x)) (lattice d)))
    (hz : 0 ∉ Icc a b) :
    ∃ δ > 0, Bornology.IsBounded (H ⁻¹' Icc (a-δ) (b+δ)) := by
  obtain ⟨δ,hδ,he⟩ : ∃ δ : ℝ, 0 < δ ∧ (0 : ℝ) ∉ Icc (a-δ) (b+δ) := by
    by_cases h : 0 < a
    · exact ⟨a/2,by linarith,fun hh => by linarith [hh.1]⟩
    have hh : b < 0 := lt_of_not_ge (fun hb => hz ⟨le_of_not_gt h,hb⟩)
    exact ⟨-b/2,by linarith,fun hm => by linarith [hm.2]⟩
  have hc := ((hn.good 0).compact ()).isCompact.image (coord d).continuous
  refine ⟨δ,hδ,hc.isBounded.subset ?_⟩
  intro x hx
  refine ⟨(coord d).symm x,subset_tsupport _ ?_,(coord d).apply_symm_apply x⟩
  have hne : H x ≠ 0 := fun h => he (h ▸ (show H x ∈ Icc (a-δ) (b+δ) from hx))
  simp [mode,Symbol.principal]
  exact hne

theorem toroidal_compact (hc : Continuous H) (hab : a < b)
    (hac : (volume.restrict (H ⁻¹' Icc a b)).map H ≪ volume)
    (hz : 0 ∉ Icc a b)
    (hK : 0 < K) (hp : Represents θ K Q p)
    (h₀ : p 0 = Symbol.principal (fun _ x => H (coord d x)) (lattice d))
    (hsa : ∀ h, IsSelfAdjoint (Q h))
    (hJ : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc a b)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, Reads (Q h) (S h)) :
    Weyl d (fun h => (S h).read) (volume.real (H ⁻¹' Icc a b)) := by
  have hn := hp.nice 0
  rw [h₀] at hn
  obtain ⟨δ,hδ,hB⟩ := compact_band hn hz
  exact toroidal hc hab hac hδ hB hK hp h₀ hsa hJ hs

end BerryTabor.Weyl

