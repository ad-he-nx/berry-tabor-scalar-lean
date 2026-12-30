module

public import BerryTabor.ConcentrationProbe
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-!
# The scales and indexing of the compact probe

An index records a chart, a scale, and a cube. At scale zero there is one
slot for the initial random polynomial. Scale one may be set to zero.
For j ≥ 2 the chart has j² subdivisions per direction, with amplitude
2^(-j/4). The estimates below only require polynomial growth in j for each
fixed derivative order before multiplying by this amplitude.
-/

open Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Probe

/-- Scale zero has a single slot in every dimension. -/
abbrev Cube (d j : ℕ) := Fin d → Fin (if j = 0 then 1 else j^2)
abbrev Cell (d : ℕ) := Σ j : ℕ, Cube d j
abbrev Index (d : ℕ) := ℕ × Cell d

theorem cube_count (d : ℕ) {j : ℕ} (hj : 0 < j) :
    Fintype.card (Cube d j) = j^(2*d) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ite_eq_right hj.ne', pow_mul]

theorem initial_count (d : ℕ) : Fintype.card (Cube d 0) = 1 := by
  simp [Cube]

/-- At scale j expose exactly these chart/cube coordinates. -/
def selected (d : ℕ) (charts : Finset ℕ) (j : ℕ) : Finset (Index d) :=
  (charts ×ˢ (Finset.univ : Finset (Cube d j))).map
    ⟨fun z => (z.1, ⟨j, z.2⟩), by
      rintro ⟨n,x⟩ ⟨m,y⟩ h
      simpa only [Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using h⟩

theorem selected_count (d : ℕ) (charts : Finset ℕ) {j : ℕ} (hj : 0 < j) :
    (selected d charts j).card = charts.card * j^(2*d) := by
  rw [selected, Finset.card_map, Finset.card_product, Finset.card_univ, cube_count d hj]

theorem mem_selected {d j : ℕ} {charts : Finset ℕ} {q : Index d} :
    q ∈ selected d charts j ↔ q.1 ∈ charts ∧ q.2.1 = j := by
  constructor
  · intro h
    obtain ⟨⟨n,x⟩, hn, rfl⟩ := Finset.mem_map.mp h
    exact ⟨(Finset.mem_product.mp hn).1, rfl⟩
  · rcases q with ⟨n, ⟨k, x⟩⟩
    rintro ⟨hn, hk⟩
    change k = j at hk
    subst k
    exact Finset.mem_map.mpr ⟨(n,x), Finset.mem_product.mpr ⟨hn, Finset.mem_univ _⟩, rfl⟩

def amplitude (j : ℕ) : ℝ := (2 : ℝ)^(-(j : ℝ)/4)

theorem amplitude_pos (j : ℕ) : 0 < amplitude j := Real.rpow_pos_of_pos (by norm_num) _

theorem amplitude_geometric (j : ℕ) :
    amplitude j = ((2 : ℝ)^(-(1 : ℝ)/4))^j := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  unfold amplitude
  congr 1
  ring

theorem summable_pow_amplitude (p : ℕ) :
    Summable fun j : ℕ => (j : ℝ)^p * amplitude j := by
  simp_rw [amplitude_geometric]
  apply summable_pow_mul_geometric_of_norm_lt_one
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- A polynomial loss in the number of cubes and in the bounds on the
individual derivatives is summable at each fixed order. No bound is needed
on the degree of the polynomial as the derivative order increases. -/
theorem summable_cells {d : ℕ} {v : Cell d → ℝ} (h0 : ∀ q, 0 ≤ v q)
    {C : ℝ} {p : ℕ}
    (hv : ∀ᶠ j in atTop, ∀ q : Cube d j, v ⟨j,q⟩ ≤ C * (j : ℝ)^p * amplitude j) :
    Summable v := by
  refine (summable_sigma_of_nonneg h0).mpr ⟨fun _ => Summable.of_finite, ?_⟩
  apply ((summable_pow_amplitude (2*d+p)).mul_left C).of_norm_bounded_eventually_nat
  filter_upwards [hv, eventually_gt_atTop 0] with j hj hj0
  rw [Real.norm_of_nonneg (tsum_nonneg (fun _ => h0 _)), tsum_fintype]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun q _ => hj q)).trans
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, cube_count _ hj0,
    Nat.cast_pow, pow_add]
  exact le_of_eq (by ring)

/-- Turn the polynomial derivative estimates for one box into a smooth
series object. The first finitely many scales may have separate bounds. -/
def geometricSeries {d : ℕ} {U : Cell d → Type*} [∀ i, TopologicalSpace (U i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (term : ∀ i, U i → E → ℝ) (smooth : ∀ i u, ContDiff ℝ ∞ (term i u))
    (joint : ∀ (k : ℕ) i, Continuous (fun z : U i × E => iteratedFDeriv ℝ k (term i z.1) z.2))
    (v : ℕ → Cell d → ℝ) (h0 : ∀ k q, 0 ≤ v k q)
    (hbound : ∀ k i u x, ‖iteratedFDeriv ℝ k (term i u) x‖ ≤ v k i)
    (hpoly : ∀ k, ∃ (C : ℝ) (p : ℕ), ∀ᶠ j in atTop, ∀ q : Cube d j,
      v k ⟨j,q⟩ ≤ C * (j : ℝ)^p * amplitude j) : Series U E where
  term := term
  smooth := smooth
  joint := joint
  bound := v
  summable k := by
    obtain ⟨_, _, h⟩ := hpoly k
    exact summable_cells (h0 k) h
  estimate := hbound

end BerryTabor.Probe
