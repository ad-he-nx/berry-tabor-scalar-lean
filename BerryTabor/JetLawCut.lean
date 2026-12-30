module

public import BerryTabor.JetRealization
public import BerryTabor.JetLeaves
public import BerryTabor.RephaseExtension
public import BerryTabor.UnityLeftCompact

@[expose] public section


/-! # Compactly supported realizations of a differential symbol law -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Angular
open Transport Division
open scoped ContDiff
variable {d n k : ℕ}

namespace SymbolLaw
variable (G : SymbolLaw d k) (χ : Plane.Cut (Left.Data d)) (ψ : Plane.Cut (E d))
    {α : PhasePoint d → E d}

def masked (n : ℕ) (α : PhasePoint d → E d) (v : Angular.Input d (n+k))
    (z : Left.Data d) : ℂ := (χ.val z * ψ.val z.2.1) • G.sample n α v z

theorem masked_smooth (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ (fun w : Angular.Input d (n+k) × Left.Data d =>
      G.masked χ ψ n α w.1 w.2) :=
  ((χ.smooth.comp contDiff_snd).mul
    (ψ.smooth.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).smul
    (G.sample_smooth hα)

theorem masked_compact (v : Angular.Input d (n+k)) :
    tsupport (G.masked χ ψ n α v) ⊆ tsupport χ.val := by
  apply closure_mono
  intro z hz h
  exact hz (by simp [masked,show χ.val z = 0 from h])

theorem masked_flat {v : Angular.Input d (n+k)} {w : PhasePoint d}
    {σ : Plane.Spatial d} (hα : ContDiff ℝ ∞ α)
    (hs : ∀ z : Left.Data d, σ.val z ≠ 0 → ψ.val z.2.1 = 1)
    (hh : w.1 ∈ tsupport ψ.val → (∀ᶠ z in 𝓝 ((0:ℝ),w), χ.val z = 1) ∧
      Flat n (G.sample n α v - σ.val) (0,w)) :
    Flat n (G.masked χ ψ n α v - σ.val) (0,w) := by
  by_cases hw : w.1 ∈ tsupport ψ.val
  · obtain ⟨hc,he⟩ := hh hw
    have hu : ContDiff ℝ ∞ (G.sample n α v) :=
      (G.sample_smooth hα).comp (contDiff_const.prodMk contDiff_id)
    apply (he.smul (hu.sub σ.smooth) (ψ.smooth.comp (contDiff_fst.comp contDiff_snd))).congr
    filter_upwards [hc] with z hz
    simp only [masked,Pi.sub_apply,hz,one_mul,smul_sub]
    by_cases h : σ.val z = 0
    · simp [h]
    simp only [Function.comp_apply,hs z h,one_smul]
  apply Flat.of_eventually
  have hc : Continuous (fun z : Left.Data d => z.2.1) := continuous_snd.fst
  filter_upwards [hc.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hw)] with z hz
  have hz' : ψ.val z.2.1 = 0 := hz
  have he : σ.val z = 0 := by_contra fun hn => zero_ne_one (hz'.symm.trans (hs z hn))
  simp [masked,hz',he]

end SymbolLaw
end BerryTabor.Canonical.Unity
