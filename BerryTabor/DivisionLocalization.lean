module

public import BerryTabor.DivisionTemperateMaps
public import BerryTabor.JetSymbol

@[expose] public section


/-! # The complete symbol after multiplication by a fixed input cutoff -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter Function
open Canonical.Division
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ β : Spatial d} {ρ : Cut (E d)}

def Cut.schwartz (ρ : Cut (E d)) : Amp d :=
  (ρ.compact.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ρ.smooth)

namespace Spatial

def localized (σ : Spatial d) (ρ : Cut (E d)) (hσ : HasTemperateGrowth σ.val) :
    Spatial d where
  val := Temp.avg (𝓕 ρ.schwartz) (Temp.raw σ.val)
  smooth := Temp.smooth _ (Temp.growth_raw hσ)
  foot := by
    obtain ⟨K,hK,hs⟩ := σ.foot
    refine ⟨K,hK,fun h x ξ hn => ?_⟩
    by_contra hx
    have hz (t) : σ.val (h,x,t) = 0 := Classical.byContradiction fun ht => hx (hs _ _ _ ht)
    exact hn (by simp [Temp.avg,Temp.raw,Temp.translate,hz])

theorem localized_zero (ρ : Cut (E d)) (hσ : HasTemperateGrowth σ.val) (w : E d × E d) :
    (σ.localized ρ hσ).val (0,w) = σ.val (0,w) * (bump ρ).val (0,w) := by
  have hh : (𝓕⁻ (𝓕 ρ.schwartz)) w.1 = (bump ρ).val (0,w) := by
    rw [FourierTransform.fourierInv_fourier_eq]
    rfl
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at hh
  rw [← hh,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Temp.raw,Temp.translate,zero_smul,add_zero,Temp.osc_formula,real_inner_comm t w.1,
    smul_eq_mul]
  ring

theorem localized_sub (ρ : Cut (E d)) (hσ : HasTemperateGrowth σ.val)
    (hβ : HasTemperateGrowth β.val) :
    (σ.localized ρ hσ).val - (β.localized ρ hβ).val =
      Temp.avg (𝓕 ρ.schwartz) (Temp.raw (σ.val-β.val)) := by
  ext1 z
  change (∫ t, (𝓕 ρ.schwartz) t • Temp.raw σ.val (z,t)) -
    (∫ t, (𝓕 ρ.schwartz) t • Temp.raw β.val (z,t)) = _
  rw [← integral_sub (Temp.integrable _ (Temp.growth_raw hσ) z)
    (Temp.integrable _ (Temp.growth_raw hβ) z)]
  simp [Temp.avg,Temp.raw,sub_mul,mul_sub]

theorem localized_flat (ρ : Cut (E d)) (hσ : HasTemperateGrowth σ.val)
    (hβ : HasTemperateGrowth β.val) {w : E d × E d}
    (hx : Flat n (σ.val-β.val) (0,w)) :
    Flat n ((σ.localized ρ hσ).val - (β.localized ρ hβ).val) (0,w) := by
  rw [localized_sub]
  refine Temp.flat _ (Temp.growth_raw (hσ.sub hβ)) (fun t => ?_)
  have he : Temp.translate ((0,w),t) = (0,w) := by simp [Temp.translate]
  rw [← he] at hx
  refine (hx.comp (hσ.sub hβ).1 Temp.translated.1).cmul
    ((hσ.sub hβ).1.comp Temp.translated.1) ?_
  have h : HasTemperateGrowth (id : Left.Data d × E d → Left.Data d × E d) := .id
  exact (Temp.osc (Temp.fst (Temp.snd (Temp.fst h))) (Temp.snd h)).1

end Spatial
end BerryTabor.Canonical.Transport.Plane
