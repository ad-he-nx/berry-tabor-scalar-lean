module

public import BerryTabor.FrameBridgeChart
public import BerryTabor.FrameBridgeIntegral

@[expose] public section


/-!
# A chart constructor using forward expansions only

All three matrix products are taken to the single precision d + 2K.
The inverse polynomial and the compatibility check are on coefficients,
and no backward localization or frame hypothesis occurs.
-/
open Set Filter Topology MeasureTheory

noncomputable section
namespace BerryTabor.Polar
open IntegralActions Symbol Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)

local instance frameBridgeForwardSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance frameBridgeForwardProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d K N : ℕ} {θ : Offset d} {s : Amplitudes d}
    {T : Family (Operators (Angular.Physical d))}

theorem Matrices.step (h : Matrices (K+1) θ T s) (hs : Regular (s K)) :
    Matrices K θ T s := by
  obtain ⟨B,hB,hb,hr⟩ := h
  obtain ⟨C,hC,hc,hc'⟩ := hs.rapid.controlled
  refine ⟨fun w => B w + C (integerAction d w),
    hB.add ((integerAction d).summable_iff.mpr hC),
    fun w => add_nonneg (hb _) (hc _),?_⟩
  filter_upwards [hr,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with t ht (hp : 0 < t) (hl : t < 1) z w
  have hh := ht z w
  rw [entry,Finset.sum_range_succ,← sub_sub] at hh
  have hs' := hc' (integerAction d w) () (mid θ t (integerAction d w) () (integerAction d z))
  rw [modes_apply,label_integerAction] at hs'
  rw [entry,add_mul]
  refine (norm_le_norm_sub_add _ ((t : ℂ)^K *
    mFourierCoeff (fun v => (s K (mid θ t (integerAction d w) () (integerAction d z)) v : ℂ)) w)).trans
      (add_le_add (hh.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hl.le (Nat.le_succ K)) (hb w)
  · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hs' (by positivity)

theorem Matrices.lower (h : Matrices N θ T s) (hs : ∀ i < N, Regular (s i))
    (hk : K ≤ N) : Matrices K θ T s := by
  induction N with
  | zero =>
    rw [show K = 0 by omega]
    exact h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with he|hl
    · rw [he]
      exact h
    · exact ih (h.step (hs n (by omega))) (fun i hi => hs i (by omega)) (by omega)

abbrev forwardOrder (d : ℕ) := d + (order d + order d)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {k r : ℕ} {P : ℝ → Y →ₗ.[ℂ] Y} {S O D : Set (Space d)} {H : Space d → ℝ}
    {g : OpenPrescription O r} {p : OpenPrescription O k}
    {A L : Map (Angular.Physical d) Y} {a c : Amplitudes d}

/-- A finite collection of symbol identities, at the single angular mode zero. -/
def CompatibleForward (D : Set (Space d)) (a c s : Amplitudes d) : Prop :=
  ∀ i < forwardOrder d, ∀ x ∈ D,
    DiagonalTest.schurJet (forwardOrder d) (order d+d)
      (coefficients (forwardOrder d) a) (coefficients (forwardOrder d) c)
      (coefficients (forwardOrder d) s) i () x 0 = 0

/-- We can check compatibility with one signed integral per coefficient. -/
theorem CompatibleForward.of_means {D : Set (Space d)} {θ : Offset d}
    {A L : Map (Angular.Physical d) Y} {a c s : Amplitudes d}
    (ho : IsOpen D)
    (ha : ∀ i < forwardOrder d, Regular (a i))
    (hc : ∀ i < forwardOrder d, Regular (c i))
    (ht : ∀ i < forwardOrder d, Regular (s i))
    (hgram : Matrices (forwardOrder d) θ (pair A A) a)
    (henergy : Matrices (forwardOrder d) θ (pair A L) c)
    (hsquare : Matrices (forwardOrder d) θ (pair L L) s)
    (hm : DiagonalTest.meanTest D (forwardOrder d)
      (DiagonalTest.schurJet (forwardOrder d) (order d+d)
        (coefficients (forwardOrder d) a) (coefficients (forwardOrder d) c)
        (coefficients (forwardOrder d) s))) : CompatibleForward D a c s :=
  DiagonalTest.schur_zero (hgram.rep ha) (henergy.rep hc) (hsquare.rep ht) ho hm

def DiagonalChart.of_forward (ho : IsOpen D) (hs : S ⊆ D) (hi : D ⊆ O)
    (hgraph : Graph P A L)
    (ha : ∀ i < forwardOrder d, Regular (a i))
    (hc : ∀ i < forwardOrder d, Regular (c i))
    (ht : ∀ i < forwardOrder d, Regular (s i))
    (hgram : Matrices (forwardOrder d) θ (pair A A) a)
    (henergy : Matrices (forwardOrder d) θ (pair A L) c)
    (hsquare : Matrices (forwardOrder d) θ (pair L L) s)
    (hunit : ∀ x ∈ D, a 0 x = 1)
    (hag : ∀ x ∈ S, ∀ i < order d, a i =ᶠ[𝓝 x] rawAmplitude g H 1 i)
    (hcg : ∀ x ∈ S, ∀ i < order d, c i =ᶠ[𝓝 x] rawAmplitude p H H i)
    (hcomp : CompatibleForward D a c s) : DiagonalChart P S H g p where
  D := D
  opened := ho
  collar := hs
  inside := hi
  θ := θ
  A := A
  L := L
  graph := hgraph
  squareSymbol := s
  squareRegular := ht 0 (by unfold forwardOrder order; omega)
  square := hsquare.lower ht (by unfold forwardOrder order; omega)
  gramSymbol := a
  energySymbol := c
  gramRegular i h := ha i (by unfold forwardOrder; omega)
  energyRegular i h := hc i (by unfold forwardOrder; omega)
  gram := hgram.lower ha (by unfold forwardOrder; omega)
  energy := henergy.lower hc (by unfold forwardOrder; omega)
  leading := hunit
  gram_germ := hag
  energy_germ := hcg
  frame := DiagonalTest.of_jets (K := order d) (hgram.rep ha) (henergy.rep hc)
    (hsquare.rep ht) hcomp

end BerryTabor.Polar
