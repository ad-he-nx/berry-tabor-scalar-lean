module

public import BerryTabor.AtlasModel
public import BerryTabor.SmoothTrace
public import BerryTabor.RarePhase

@[expose] public section


/-! # The scalar theorem with explicit geometric and semiclassical inputs -/
noncomputable section
namespace BerryTabor.ActionAtlas
open Filter MeasureTheory Set Probe Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)
open Selection

variable {H E : Type} [MeasurableSpace H] [MetricSpace E] [AddCommGroup E]
    {shift : H → E → H} {n : ℕ} (A : ActionAtlas shift (n+2))
    (R : ℚ → ℕ → Jet.Rule (n+2)) (u : H)
    (V : PhaseBand) (S : ℝ → SpectralBand)

def action (j : ℕ) := (A.read j u).val

def regular := ∀ j, ∀ᵐ x ∂volume.restrict (A.O j), Jets.Regular (A.action u j) x

lemma smooth (j : ℕ) : ContDiff ℝ ∞ (A.action u j) := (A.read j u).smooth

lemma nonzero (hr : A.regular u) (j : ℕ) :
    ∀ᵐ x ∂volume.restrict (A.O j), partial₀ (A.action u j) x ≠ 0 :=
  Batch.Moving.partial_nonzero (hr j)

/-- Analytic inputs on an arbitrary regular finite family. The construction
of this family, its volume, signs and derivative bounds are internal. -/
def Quantized : Prop :=
  Nonempty (TraceLaw V (n+2) S) ∧
  ∀ (hp : V.Projects A.O (A.action u)) (hr : A.regular u)
    (B : Selection V A.O (A.action u)) (G : B.Geometry),
      Nonempty (Realization G (A.smooth u) hp (A.nonzero u hr) R S)


theorem conclusion (hr : A.regular u) (ht : A.Tested R u)
    (hp : V.Projects A.O (A.action u)) (hq : A.Quantized R u V S) :
    V.Conclusion (n+2) S := by
  obtain ⟨⟨T⟩,hc⟩ := hq
  have hd : 0 < n+2 := by omega
  have ha := hp.ac (A.smooth u) (A.nonzero u hr)
  let W := V.cumulative ha
  have hm : W.band.mass = V.mass := by
    change V.F V.b - V.F V.a = _
    rw [V.bottom ha,V.top,add_sub_cancel_left]
  refine V.conclusion_of_weak ha (poisson_of_charts hd W.physical
    (hm.symm ▸ T.weyl ha) ?_).weak
  intro ε hε
  obtain ⟨B,hB⟩ := select_regular A.opened (A.smooth u) hr hp hε
  obtain ⟨G⟩ := B.geometry (A.smooth u)
  obtain ⟨Z⟩ := hc hp hr B G
  let Y := G.model (A.smooth u) hp (A.nonzero u hr) Z.θ
  obtain ⟨q,hq,hsmall⟩ := exists_rat_btwn (Y.threshold_pos hd hε)
  have he := ht B.m B.L B.κ B.F q B.pos B.rat (fun i => (B.sub i).trans inter_subset_left) B.sep
  have hn := Z.M.normal_forms hd hε T.band Z.egorov hq hsmall
  refine ⟨_,B.density,Z.rational hq he,V.dominates ha Y.contained_volume,hm.symm ▸ hB,?_⟩
  rw [hm]
  exact (Z.M.effective hq).sites hd hε hn hB

end BerryTabor.ActionAtlas
