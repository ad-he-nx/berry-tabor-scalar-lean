module

public import BerryTabor.RareCells

@[expose] public section


/-!
# First-moment and maximum-cube estimates

The rates required of the lattice quadrature are K ε → 0, C F → 0 and
D → 0. No independence inside a single cube is required.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Topology

noncomputable section

namespace BerryTabor.Rare.Model

/-- Single-scale geometric data and bounds on the continuous density.
V dominates the volume and the weighted site count, F the face discrepancy,
S the largest continuous cube density, and T the integrated projection error. -/
structure CellInput (M : Model) (B : Band) (ρ₀ : ℝ → ℝ)
    (ε K C D V F S T : ℝ) extends M.Cells K C D where
  K_nonneg : 0 ≤ K
  C_nonneg : 0 ≤ C
  D_nonneg : 0 ≤ D
  S_nonneg : 0 ≤ S
  card : (∑ q, ((M.active q).card : ℝ) * ε) ≤ V
  volume : (∑ q, toCells.area q) ≤ V
  faces : (∑ q, toCells.face ε q) ≤ F
  slice : ∀ q e, toCells.cube q e ≤ S
  integrable_error : Integrable (fun e => |toCells.total e - ρ₀ e|) B.μ
  projection : (∫ e, |toCells.total e - ρ₀ e| ∂B.μ) ≤ T

/-- The non-test part of the total lattice error bound. -/
def cellBound (ε K C D V F R : ℝ) : ℝ :=
  V * (K * ε * R) + C * F + D * V

namespace CellInput

variable {M : Model} {B : Band} {ρ : ℝ → ℝ} {ε K C D V F S T : ℝ}
    (P : M.CellInput B ρ ε K C D V F S T)

include P in
lemma total_cost {R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) :
    (∑ q, P.toCells.cost ε R q) ≤ cellBound ε K C D V F R := by
  rw [P.toCells.sum_cost, cellBound, mul_right_comm K R ε]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right P.card
    (mul_nonneg (mul_nonneg P.K_nonneg hε.le) hR))
    (mul_le_mul_of_nonneg_left P.faces P.C_nonneg))
    (mul_le_mul_of_nonneg_left P.volume P.D_nonneg)

include P in
lemma mass_bound (p : Test) (hphys : ∀ e, B.ρ e = 1)
    {R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (hs : ∀ t, R < |t| → p.factor t = 1) :
    (M.experiment B p ε).massError B.μ (fun e => p.mass * ρ e) ≤
      p.mass * (cellBound ε K C D V F R + T) :=
  (P.toCells.massError_bound B p hphys hε P.K_nonneg hs ρ P.integrable_error).trans
    (mul_le_mul_of_nonneg_left (add_le_add (P.total_cost hε hR) P.projection) p.mass_nonneg)

include P in
lemma cube_bound (p : Test) (hphys : ∀ e, B.ρ e = 1)
    {R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (hs : ∀ t, R < |t| → p.factor t = 1) :
    0 ≤ p.mass * (S + cellBound ε K C D V F R) ∧ ∀ e q,
      mass (M.experiment B p ε).P (M.experiment B p ε).g e q ≤
        p.mass * (S + cellBound ε K C D V F R) := by
  constructor
  · exact mul_nonneg p.mass_nonneg (add_nonneg P.S_nonneg
      ((sum_nonneg (fun q _ => P.toCells.cost_nonneg hε P.K_nonneg P.C_nonneg
        P.D_nonneg hR q)).trans (P.total_cost hε hR)))
  · intro e q
    exact (P.toCells.cube_mass_bound B p hphys hε P.K_nonneg P.C_nonneg P.D_nonneg
      hR hs P.slice e q).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (P.total_cost hε hR) _) p.mass_nonneg)

end CellInput

/-- Uniform estimates with varying background, cube geometry and lattice shifts. -/
structure FirstEstimates (B : Band) (ρ : ℝ → ℝ) (d : ℕ) (M : ℝ → Model) where
  V : ℝ
  K : ℝ → ℝ
  C : ℝ → ℝ
  D : ℝ → ℝ
  F : ℝ → ℝ
  S : ℝ → ℝ
  T : ℝ → ℝ
  translation : Tendsto (fun h => K h * h^d) (𝓝[>] 0) (𝓝 0)
  faces : Tendsto (fun h => C h * F h) (𝓝[>] 0) (𝓝 0)
  variation : Tendsto D (𝓝[>] 0) (𝓝 0)
  slice : Tendsto S (𝓝[>] 0) (𝓝 0)
  projection : Tendsto T (𝓝[>] 0) (𝓝 0)
  cells : ∀ᶠ h : ℝ in 𝓝[>] 0, Nonempty
    ((M h).CellInput B ρ (h^d) (K h) (C h) (D h) V (F h) (S h) (T h))

namespace FirstEstimates

variable {B : Band} {ρ : ℝ → ℝ} {d : ℕ} {M : ℝ → Model}
    (P : FirstEstimates B ρ d M)

def bound (R h : ℝ) := cellBound (h^d) (P.K h) (P.C h) (P.D h) P.V (P.F h) R

theorem bound_limit (R : ℝ) :
    Tendsto (P.bound R) (𝓝[>] 0) (𝓝 0) := by
  unfold bound cellBound
  simpa using
    (((P.translation.mul_const R).const_mul P.V).add P.faces).add (P.variation.mul_const P.V)

include P in
theorem first (p : Test) (hphys : ∀ e, B.ρ e = 1) :
    Tendsto (fun h => ((M h).experiment B p (h^d)).massError B.μ (fun e => p.mass * ρ e))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R,hR,hs⟩ := p.exists_radius
  have ht : Tendsto (fun h => p.mass * (P.bound R h + P.T h)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((P.bound_limit R).add P.projection).const_mul p.mass
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun h => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [P.cells, self_mem_nhdsWithin] with h hh hpos
  obtain ⟨X⟩ := hh
  exact X.mass_bound p hphys (pow_pos hpos _) hR.le hs

include P in
theorem small (p : Test) (hphys : ∀ e, B.ρ e = 1) :
    ∃ b : ℝ → ℝ, Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ b h ∧ ∀ e q,
        mass ((M h).experiment B p (h^d)).P ((M h).experiment B p (h^d)).g e q ≤ b h := by
  obtain ⟨R,hR,hs⟩ := p.exists_radius
  refine ⟨fun h => p.mass * (P.S h + P.bound R h), ?_, ?_⟩
  · simpa using (P.slice.add (P.bound_limit R)).const_mul p.mass
  · filter_upwards [P.cells, self_mem_nhdsWithin] with h hh hpos
    obtain ⟨X⟩ := hh
    exact X.cube_bound p hphys (pow_pos hpos _) hR.le hs

end FirstEstimates
end BerryTabor.Rare.Model
