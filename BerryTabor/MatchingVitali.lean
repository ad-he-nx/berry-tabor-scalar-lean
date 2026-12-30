module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Covering.Vitali

@[expose] public section


/-!
# Finite disjoint approximation inside a regular band

A fine family of admissible closed regions with bounded eccentricity
contains finite disjoint subfamilies covering arbitrarily close to full
action volume. Centers need not be the centers of the regions, allowing
countable families of rational boxes.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter Metric
open scoped NNReal Topology Function

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- At each scale there is a small closed admissible region near x with
inradius at least its outer radius divided by C. -/
def FineAt (P : Set V → Prop) (C : ℝ) (x : V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (R : Set V) (r : ℝ) (y : V), 0 < r ∧ r ≤ ε ∧
    IsClosed R ∧ P R ∧ closedBall y (r / C) ⊆ R ∧ R ⊆ closedBall x r

variable (μ : Measure V) [μ.IsAddHaarMeasure]

/-- Extract finitely many disjoint regions up to an arbitrarily small
volume loss. The exceptional points may be any null subset of s. -/
theorem finite_cover (s : Set V) (hs : μ s ≠ ⊤) (P : Set V → Prop)
    (hsub : ∀ R, P R → R ⊆ s) {C : ℝ} (hC : 0 < C)
    (hf : ∀ᵐ x ∂μ, x ∈ s → FineAt P C x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (R : Fin n → Set V), Pairwise (Disjoint on R) ∧
      (∀ j, P (R j)) ∧ μ.real s - μ.real (⋃ j, R j) < ε := by
  classical
  let G := {x : V | x ∈ s ∧ FineAt P C x}
  let T := V × ℝ × Set V
  let t : Set T := {a | 0 < a.2.1 ∧ IsClosed a.2.2 ∧ P a.2.2 ∧
      (∃ y, closedBall y (a.2.1 / C) ⊆ a.2.2) ∧ a.2.2 ⊆ closedBall a.1 a.2.1}
  let r (a : T) := a.2.1
  let c (a : T) := a.1
  let B (a : T) := a.2.2
  let K := ((3 * C) ^ Module.finrank ℝ V).toNNReal
  have hm (a) (ha : a ∈ t) : μ (closedBall (c a) (3 * r a)) ≤ K * μ (B a) := by
    obtain ⟨y, hy⟩ := ha.2.2.2.1
    have hr : 0 < r a := ha.1
    rw [show 3 * r a = (3 * C) * (r a / C) by field_simp,
      μ.addHaar_closedBall_mul (c a) (by positivity) (by positivity),
      ← μ.addHaar_closedBall_center y (r a / C)]
    exact mul_le_mul_right (measure_mono hy) _
  have hi (a) (ha : a ∈ t) : (interior (B a)).Nonempty := by
    obtain ⟨y, hy⟩ := ha.2.2.2.1
    exact ⟨y, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (closedBall_mem_nhds _ (div_pos ha.1 hC)) hy)⟩
  have hsmall (x : V) (hx : x ∈ G) (δ : ℝ) (hδ : 0 < δ) :
      ∃ a ∈ t, r a ≤ δ ∧ c a = x := by
    obtain ⟨R, u, y, hu, huδ, hR, hP, hy, hx'⟩ := hx.2 δ hδ
    exact ⟨(x, u, R), ⟨hu, hR, hP, ⟨y, hy⟩, hx'⟩, huδ, rfl⟩
  obtain ⟨u, hut, hu, hdis, hnull⟩ := Vitali.exists_disjoint_covering_ae μ G t (fun _ => K) r c B
    (fun _ ha => ha.2.2.2.2) hm hi (fun _ ha => ha.2.1) hsmall
  have hae : s =ᵐ[μ] ⋃ a ∈ u, B a := by
    have hx : ∀ᵐ x ∂μ, x ∉ G \ ⋃ a ∈ u, B a := by
      simp only [ae_iff, not_not]
      exact hnull
    filter_upwards [hf, hx] with x hfx hx
    constructor
    · intro hxs
      exact by_contra fun hn => hx ⟨⟨hxs, hfx hxs⟩, hn⟩
    · intro hm
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hm
      exact hsub _ (hut ha).2.2.1 hxa
  let : Countable ↥u := hu.to_subtype
  let U (v : Finset ↥u) := ⋃ i : ↥v, B i.val.val
  have hmono : Monotone U := by
    intro v w hvw x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i.val, hvw i.property⟩, hi⟩
  have hU : (⋃ v, U v) = ⋃ a ∈ u, B a := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv⟩ := mem_iUnion.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hv
      exact mem_iUnion₂.mpr ⟨_, i.val.property, hi⟩
    · intro hx
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨{⟨a, ha⟩}, mem_iUnion.mpr ⟨⟨⟨a, ha⟩, by simp⟩, hxa⟩⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU, ← measure_congr hae] at hlim
  have hreal : Tendsto (fun v => μ.real (U v)) atTop (𝓝 (μ.real s)) :=
    (ENNReal.tendsto_toReal hs).comp hlim
  obtain ⟨v, hv⟩ := (hreal.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  let e := (Fintype.equivFin ↥v).symm
  refine ⟨_, fun j => B (e j).val.val, ?_, fun j => (hut (e j).val.property).2.2.1, ?_⟩
  · intro j k hjk
    exact hdis (e j).val.property (e k).val.property
      (fun he => hjk (e.injective (Subtype.ext (Subtype.ext he))))
  · rw [e.surjective.iUnion_comp (fun i => B i.val.val)]
    exact (sub_lt_comm.mp hv)

end BerryTabor.Matching
