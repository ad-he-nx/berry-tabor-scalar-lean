module

public import BerryTabor.Quantization
public import BerryTabor.Prevalence

@[expose] public section


/-!
# Reduction using the unconjugated model

The regularity event only needs the original operator, the chart
calculus, and control of the corrected grid for positive rational cutoffs.
The small-divisor threshold and the quasimode matching are derived.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology

namespace Symbol.Model
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [Nontrivial F] {d : ℕ} {V : PhaseBand} {r : Profile}
    {G : ChartModel d V r} (M : Model G F) {S : ℝ → SpectralBand}

def word (δ : ℝ) := M.rules.steps M.P δ (d+2) (order d - 1)

omit [Nontrivial F] in
theorem normalized {δ : ℝ} (hδ : 0 < δ) :
    Word M.C (M.word δ) ∧ twist (M.word δ) M.P ∈ M.C.ops ∧
    M.C.c 0 (twist (M.word δ) M.P) = principal (G.H 0) G.L ∧
    Localized M.C G.charts.ω δ (d+2) (order d - 1) (twist (M.word δ) M.P) :=
  M.rules.normalize M.op M.sa M.first hδ (by omega) _ (by unfold order; omega)

/-- The corrected grid for a prescribed cutoff is computed by a fixed
recursion from the initial chart operator and the quantization rule. -/
def effective {δ : ℝ} (hδ : 0 < δ) : ChartModel d V r :=
  G.corrected (M.levels (M.word δ)) (M.same_principal (M.normalized hδ).2.2.1)

theorem normal_forms (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (hj : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc V.a V.b)
    (he : Egorov M S) {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < G.threshold hd hε) :
    (M.effective hδ).NormalForms S hd hε := by
  obtain ⟨hw,hq,hp,hl⟩ := M.normalized hδ
  exact M.realize hd hε hj he hδ hsmall hw hq hp hl
end Symbol.Model


namespace Candidates
variable {H : Type*} (D : Candidates H) {n : ℕ} {u : H} {V : PhaseBand} {S : ℝ → SpectralBand}

structure ChartSupply (n : ℕ) (u : H) (V : PhaseBand) (S : ℝ → SpectralBand) where
  r : Profile
  G : ChartModel (n+2) V r
  F : Type
  [normed : NormedAddCommGroup F]
  [ip : InnerProductSpace ℂ F]
  [complete : CompleteSpace F]
  [nontrivial : Nontrivial F]
  M : Symbol.Model G F
  egorov : Symbol.Egorov M S
  candidate : ∀ q : ℚ, ∀ hq : (0:ℝ) < q, ∃ k, D.good k u ∧ D.r k u = r ∧
    D.X k u = (M.effective hq).grid

/-- The order of choice is chart, then rational cutoff, then the
associated candidate. The same candidate need not work at two cutoffs. -/
theorem geometry_of_calculus
    (hj : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc V.a V.b)
    (hw : Weyl (n+2) (fun h => (S h).read) V.mass)
    (he : ∀ ε : ℝ, 0 < ε → ∃ Z : D.ChartSupply n u V S,
      V.mass - Z.r.volumeOn V.a V.b ≤ ε) : D.Geometry n u V S := by
  refine ⟨hj,hw,?_⟩
  intro ε hε
  obtain ⟨Z,hZ⟩ := he ε hε
  have hd : 0 < n+2 := by omega
  obtain ⟨q,hq,hsmall⟩ := exists_rat_btwn (Z.G.threshold_pos hd hε)
  obtain ⟨k,hk,hr,hx⟩ := Z.candidate q hq
  refine ⟨k,hk,?_⟩
  rw [hr]
  let := Z.normed
  let := Z.ip
  let := Z.complete
  let := Z.nontrivial
  exact ⟨hZ, Z.M.effective hq,hx,Z.M.normal_forms hd hε hj Z.egorov hq hsmall⟩

end Candidates
end BerryTabor
