module

public import BerryTabor.RareDensity
public import BerryTabor.RareLimits

@[expose] public section


/-!
# Lattice comparison on clipped cells

Each retained label has a measurable action cell, possibly clipped at a
boundary. Its volume need not equal ε. The total volume discrepancy controls
the face error, and the density oscillation within each cell controls the
interior error. The energy translation error comes from the site density lemma.
-/

open Filter MeasureTheory Set Finset
open scoped ENNReal Topology

noncomputable section

namespace BerryTabor.Rare.Model

/-- K bounds the energy Lipschitz constant, C the site density, and D the
variation of that density within an action cell. -/
structure Cells (M : Model) (K C D : ℝ) where
  Z : Type
  [mZ : MeasurableSpace Z]
  μ : Measure Z
  cell : M.Q → M.I → Set Z
  measurable : ∀ q, ∀ i ∈ M.active q, MeasurableSet (cell q i)
  finite : ∀ q, ∀ i ∈ M.active q, μ (cell q i) < ⊤
  disjoint : ∀ q, (↑(M.active q) : Set M.I).PairwiseDisjoint (cell q)
  center : M.Q → M.I → Z
  ρ : M.Q → Z → ℝ → ℝ
  integrable : ∀ q, ∀ i ∈ M.active q, ∀ e, IntegrableOn (fun z => ρ q z e) (cell q i) μ
  marginal : ∀ q, ∀ i ∈ M.active q, Marginal (M.law q) (M.level q i) (ρ q (center q i)) K
  bounded : ∀ q, ∀ i ∈ M.active q, ∀ e, ρ q (center q i) e ≤ C
  oscillation : ∀ q, ∀ i ∈ M.active q, ∀ z ∈ cell q i, ∀ e, |ρ q (center q i) e - ρ q z e| ≤ D

attribute [instance] Cells.mZ

namespace Cells

variable {M : Model} {K C D : ℝ} (P : M.Cells K C D)

/-- The density of the continuous comparison measure on the retained cells. -/
def cube (q : M.Q) (e : ℝ) : ℝ :=
  ∫ z in ⋃ i ∈ M.active q, P.cell q i, P.ρ q z e ∂P.μ

def total (e : ℝ) : ℝ := ∑ q, P.cube q e

def area (q : M.Q) : ℝ :=
  ∑ i ∈ M.active q, P.μ.real (P.cell q i)

def face (ε : ℝ) (q : M.Q) : ℝ :=
  ∑ i ∈ M.active q, |ε - P.μ.real (P.cell q i)|

def cost (ε R : ℝ) (q : M.Q) : ℝ :=
  (M.active q).card * ε * (K * R * ε) + C * P.face ε q + D * P.area q

lemma cube_eq (q : M.Q) (e : ℝ) :
    P.cube q e = ∑ i ∈ M.active q, ∫ z in P.cell q i, P.ρ q z e ∂P.μ :=
  integral_biUnion_finset _ (P.measurable q) (P.disjoint q)
    (fun i hi => P.integrable q i hi e)

lemma cell_error {ε : ℝ} (q : M.Q) (i : M.I)
    (hi : i ∈ M.active q) (e : ℝ) :
    |ε * P.ρ q (P.center q i) e - ∫ z in P.cell q i, P.ρ q z e ∂P.μ| ≤
      C * |ε - P.μ.real (P.cell q i)| + D * P.μ.real (P.cell q i) := by
  let c := P.ρ q (P.center q i) e
  let s := P.cell q i
  have hc : 0 ≤ c := (P.marginal q i hi).nonneg e
  have hi' : IntegrableOn (fun _ => c) s P.μ :=
    integrableOn_const (P.finite q i hi).ne
  refine (abs_sub_le _ (P.μ.real s * c) _).trans (add_le_add ?_ ?_)
  · change |ε*c - P.μ.real s*c| ≤ _
    rw [← sub_mul, abs_mul, abs_of_nonneg hc, mul_comm]
    exact mul_le_mul_of_nonneg_right (P.bounded q i hi e) (abs_nonneg _)
  · have hb := norm_setIntegral_le_of_norm_le_const (μ := P.μ)
      (f := fun z => c - P.ρ q z e) (P.finite q i hi)
      (fun z hz => by rw [Real.norm_eq_abs]; exact P.oscillation q i hi z hz e)
    rw [Real.norm_eq_abs, integral_sub hi' (P.integrable q i hi e), setIntegral_const,
      smul_eq_mul] at hb
    exact hb

lemma site_error (B : Band) (p : Test) (hphys : ∀ e, B.ρ e = 1)
    {ε R : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hR : ∀ t, R < |t| → p.factor t = 1) (q : M.Q) (i : M.I)
    (hi : i ∈ M.active q) (e : ℝ) :
    |(∫ u, M.site B p ε q i e u ∂M.law q) -
      p.mass * ∫ z in P.cell q i, P.ρ q z e ∂P.μ| ≤
      p.mass * (ε * (K * R * ε) + C * |ε - P.μ.real (P.cell q i)| +
        D * P.μ.real (P.cell q i)) := by
  have h := (P.marginal q i hi).site_error (M.measurable q i) p e hε hK hR
  have he : M.site B p ε q i e = fun u => bump p e ε (M.level q i u) := by
    funext u
    simp [site, hi, hphys, bump]
  rw [he]
  have hc := mul_le_mul_of_nonneg_left (P.cell_error (ε := ε) q i hi e) p.mass_nonneg
  rw [← abs_of_nonneg p.mass_nonneg, ← abs_mul, mul_sub] at hc
  simp only [abs_of_nonneg p.mass_nonneg] at hc
  have htr := abs_sub_le (∫ u, bump p e ε (M.level q i u) ∂M.law q)
    (p.mass * (ε * P.ρ q (P.center q i) e))
    (p.mass * ∫ z in P.cell q i, P.ρ q z e ∂P.μ)
  rw [show p.mass * (ε * P.ρ q (P.center q i) e) = ε * p.mass * P.ρ q (P.center q i) e
    by ring] at hc htr
  linarith only [h, hc, htr]

theorem cube_error (B : Band) (p : Test) (hphys : ∀ e, B.ρ e = 1)
    {ε R : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hR : ∀ t, R < |t| → p.factor t = 1) (q : M.Q) (e : ℝ) :
    |mass (M.experiment B p ε).P (M.experiment B p ε).g e q - p.mass * P.cube q e| ≤
      p.mass * P.cost ε R q := by
  rw [M.mass_eq, P.cube_eq, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun i hi => P.site_error B p hphys hε hK hR q i hi e)).trans_eq ?_)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  unfold cost area face
  ring

lemma cost_nonneg {ε R : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (q : M.Q) : 0 ≤ P.cost ε R q := by
  have ha : 0 ≤ P.area q := sum_nonneg fun _ _ => measureReal_nonneg
  have hf : 0 ≤ P.face ε q := sum_nonneg fun _ _ => abs_nonneg _
  unfold cost
  positivity

theorem cube_mass_bound (B : Band) (p : Test) (hphys : ∀ e, B.ρ e = 1)
    {ε R S : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hs : ∀ t, R < |t| → p.factor t = 1) (hc : ∀ q e, P.cube q e ≤ S) (e : ℝ) (q : M.Q) :
    mass (M.experiment B p ε).P (M.experiment B p ε).g e q ≤
      p.mass * (S + ∑ j, P.cost ε R j) := by
  have h₁ := (le_abs_self _).trans (P.cube_error B p hphys hε hK hs q e)
  have h₂ := mul_le_mul_of_nonneg_left (hc q e) p.mass_nonneg
  have h₃ := mul_le_mul_of_nonneg_left
    (single_le_sum (f := P.cost ε R) (fun j _ => P.cost_nonneg hε hK hC hD hR j)
      (mem_univ q)) p.mass_nonneg
  linarith only [h₁,h₂,h₃]

theorem total_error (B : Band) (p : Test) (hphys : ∀ e, B.ρ e = 1)
    {ε R : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hs : ∀ t, R < |t| → p.factor t = 1) (e : ℝ) :
    |(∑ q : M.Q, mass (M.experiment B p ε).P (M.experiment B p ε).g e q) -
      p.mass * P.total e| ≤ p.mass * ∑ q, P.cost ε R q := by
  rw [total, mul_sum, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun q _ => P.cube_error B p hphys hε hK hs q e)

/-- An L¹ discrepancy for the continuous comparison density controls that
of the lattice masses, including the complete error of the cell approximation. -/
theorem massError_bound (B : Band) (p : Test) (hphys : ∀ e, B.ρ e = 1)
    {ε R : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hs : ∀ t, R < |t| → p.factor t = 1) (ρ₀ : ℝ → ℝ)
    (hi : Integrable (fun e => |P.total e - ρ₀ e|) B.μ) :
    (M.experiment B p ε).massError B.μ (fun e => p.mass * ρ₀ e) ≤
      p.mass * ((∑ q, P.cost ε R q) + ∫ e, |P.total e - ρ₀ e| ∂B.μ) := by
  let c := ∑ q, P.cost ε R q
  let err (e : ℝ) := |P.total e - ρ₀ e|
  have hint : Integrable (fun e => p.mass * (c + err e)) B.μ :=
    ((integrable_const c).add hi).const_mul _
  calc
    _ ≤ ∫ e, p.mass * (c + err e) ∂B.μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint ?_
      refine ae_of_all _ fun e => ?_
      dsimp only [err]
      rw [mul_add]
      refine (abs_sub_le _ (p.mass * P.total e) _).trans <|
        add_le_add (P.total_error B p hphys hε hK hs e) ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg p.mass_nonneg]
    _ = _ := by
      have hi' : Integrable err B.μ := hi
      rw [integral_const_mul, integral_add (integrable_const c) hi']
      simp [c,err]

/-- The three quadrature costs split into site count, face mass and volume. -/
lemma sum_cost (ε R : ℝ) :
    (∑ q, P.cost ε R q) =
      (∑ q, ((M.active q).card : ℝ) * ε) * (K * R * ε) +
        C * (∑ q, P.face ε q) + D * (∑ q, P.area q) := by
  unfold cost
  rw [sum_add_distrib, sum_add_distrib, sum_mul, mul_sum, mul_sum]

end Cells
end BerryTabor.Rare.Model
