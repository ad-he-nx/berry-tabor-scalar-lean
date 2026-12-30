module

public import BerryTabor.MatchingLocalFourierCount
public import BerryTabor.MatchingLocalFourierCoerciveBasis
public import BerryTabor.MatchingLocalFourierPhase
public import BerryTabor.PacketVolume

@[expose] public section


/-!
# Compactness and the upper Weyl bound from small Fourier charts

No trace identity or choice of eigenvectors is part of the assumptions.
For each accuracy one takes a fixed finite cover and, on each chart,
a single frozen multiplier. The cover is chosen before h tends to zero.
-/

noncomputable section
namespace BerryTabor.Toroidal

open MeasureTheory Set Topology Filter
open Rare.Box (Point Label site)
open Matching (TorusSpace)
open scoped ENNReal Classical

local instance instFourierCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instFourierProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {J X Y : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [Fintype J] {P : ℝ → Y →ₗ.[ℂ] Y} {d : ℕ} {a c r h δ : ℝ}
    {H : X → ℝ} {q : J → Point d → ℝ}

abbrev ChartFrame (J Y : Type) [Fintype J] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] (d : ℕ) :=
  FourierFrame J (Label d) Y (TorusSpace (Fin d))

def sampleLevel (q : J → Point d → ℝ) (h : ℝ) (j : J) (k : Label d) := q j (site 0 h k)

structure LocalFourier (μ : Measure X) (H : X → ℝ) (P : ℝ → Y →ₗ.[ℂ] Y) (d : ℕ) : Prop where
  selfAdjoint : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)
  charts : ∀ (R r δ : ℝ), 0 < r → 0 < δ →
    ∃ (I : Type) (_ : Fintype I) (F : ChartFrame I Y d)
      (W : PhaseWeights μ F.mass d) (q : I → Point d → ℝ),
      (∀ j, Continuous (q j)) ∧ (∀ j t, Bornology.IsBounded (q j ⁻¹' Iic t)) ∧
      W.Frozen H q R r ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, F.Estimate (P h) (sampleLevel q h) δ

namespace LocalFourier

theorem graph (h : LocalFourier μ H P d) : ∀ᶠ t : ℝ in 𝓝[>] 0, CompactGraph (P t) := by
  obtain ⟨I,_,F,_,q,_,hb,_,he⟩ := h.charts 1 1 (1/64) zero_lt_one (by norm_num)
  filter_upwards [h.selfAdjoint,he,self_mem_nhdsWithin] with t hs hx (ht : 0 < t)
  exact F.graph_of_lower hs hx (fun j R => Batch.finite_ambient (hb j R) ht 0)

theorem discrete (h : LocalFourier μ H P d) : DiscreteFamily P :=
  DiscreteFamily.of_graph h.graph

theorem count (F : ChartFrame J Y d) (D : DiscreteBasis (P h))
    (he : F.Estimate (P h) (sampleLevel q h) δ)
    (hb : ∀ j t, Bornology.IsBounded (q j ⁻¹' Iic t))
    (hr : 0 < r) (hd : 0 ≤ δ) (hh : 0 < h) :
    (r^2 - δ*(1+(max |a| |c|)^2)) * (D.band a c).read.size ≤
      r^2 * ∑ j, ((PhaseWeights.window q a c r h j).card : ℝ) * F.mass j := by
  let v : (D.band a c).read.Label → (P h).domain :=
    fun i => ⟨D.basis i.val,D.dom i.val⟩
  have hm (i : (D.band a c).read.Label) : D.level i.val ∈ Icc a c :=
    ((D.band a c).mem _).mp i.property
  refine F.count he hd v (fun i => D.level i.val)
    (D.basis.orthonormal.comp Subtype.val Subtype.val_injective) (fun i => D.eigen i.val)
    (fun i => ?_) hr (fun i j k hk => ?_)
  · exact abs_le.mpr ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans (hm i).1,
      (hm i).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  by_contra! hlt
  apply hk
  apply (Batch.mem_ambient ((hb j _).subset (preimage_mono Icc_subset_Iic_self)) hh).mpr
  change q j (site 0 h k) ∈ Icc (a-r) (c+r)
  unfold sampleLevel at hlt
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hlt
  exact ⟨by linarith [(hm i).1], by linarith [(hm i).2]⟩

theorem collar_bound (h : LocalFourier μ H P d) (V : PhaseWindow μ H a c)
    (hr : 0 < r) (hd : 0 < δ) (hf : μ (H ⁻¹' Icc (a-3*r) (c+3*r)) ≠ ⊤) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (r^2 - δ*(1+(max |a| |c|)^2)) * (t^d * (bands P a c t).read.size) ≤
        r^2 * μ.real (H ⁻¹' Icc (a-3*r) (c+3*r)) := by
  obtain ⟨I,_,F,W,q,hc,hb,ho,he⟩ := h.charts (max |a| |c| + 2*r) r δ hr hd
  filter_upwards [h.discrete,he,W.lattice_count V.measurable hf hc hb hr ho,
    self_mem_nhdsWithin] with t hu ht hn (hp : 0 < t)
  rw [bands,physicalBand,dite_eq_left hu.2,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (count (a := a) (c := c) F hu.2.some ht hb hr hd.le hp)
    (pow_nonneg hp.le d)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)

theorem upper (h : LocalFourier μ H P d) (V : PhaseWindow μ H a c)
    (hf : ∃ t : ℝ, 0 < t ∧ μ (H ⁻¹' Icc (a-t) (c+t)) ≠ ⊤) :
    UpperWeyl d (bands P a c) V.band.mass := by
  intro L hL
  rw [V.mass] at hL
  obtain ⟨s,hs,hf',hL'⟩ := V.collar hf hL
  let r := s/3
  have hr : 0 < r := by unfold r; positivity
  have hs' : s = 3*r := by unfold r; ring
  rw [hs'] at hf' hL'
  let u := μ.real (H ⁻¹' Icc (a-3*r) (c+3*r))
  let C := 1+(max |a| |c|)^2
  have hu : 0 ≤ u := measureReal_nonneg
  have hC : 0 < C := by unfold C; positivity
  have hL₀ : 0 < L := hu.trans_lt hL'
  let δ := (r^2 * (L-u)/2)/(C*L)
  have hd : 0 < δ := div_pos (half_pos (mul_pos (sq_pos_of_pos hr)
    (sub_pos.mpr hL'))) (mul_pos hC hL₀)
  have he : δ*C*L = r^2 * (L-u)/2 := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_pos hC hL₀).ne'
  have hl : r^2 * u < (r^2 - δ*C)*L := by
    have := mul_pos (sq_pos_of_pos hr) (sub_pos.mpr (show u < L from hL'))
    linarith only [this,he]
  have hw : 0 < r^2 - δ*C := pos_of_mul_pos_left
    (lt_of_le_of_lt (mul_nonneg (sq_nonneg r) hu) hl) hL₀.le
  exact (h.collar_bound V hr hd hf').mono fun _ ht =>
    lt_of_mul_lt_mul_left (ht.trans_lt hl) hw.le

end LocalFourier
end BerryTabor.Toroidal
