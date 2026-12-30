module

public import BerryTabor.RarePhaseShift

@[expose] public section


/-!
# An exact finite formula for a translated Fourier column

At each nonzero h and incoming action, compact support of the
midpoint symbol leaves only finitely many outgoing lattice points.
No interchange of a series with a distribution pairing is needed.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {d : ℕ} {D : Set (Space d)} {φ : E × Space d → ℝ} {a : Arg E d → ℂ}
    {h : ℝ} {θ : Offset d}

def point (θ : Offset d) (h : ℝ) (n : lattice d) := h • ((n:Space d)+θ h ())

theorem point_add (θ : Offset d) (h : ℝ) (n k : lattice d) :
    point θ h (n+k) = point θ h n + h • (k:Space d) := by
  simp only [point,Submodule.coe_add]
  module

theorem finite_column (b : Polar.Factor D) (θ : Offset d) {h : ℝ} (hh : 0 < h)
    (n : lattice d) :
    ∃ s : Finset (lattice d), ∀ k ∉ s, b.harmonics () (mid θ h k () n) k = 0 := by
  classical
  obtain ⟨K,hK,hb⟩ := b.uniform ()
  let f (x : Space d) := (h/2)⁻¹ • (x-point θ h n)
  have hc : IsCompact (f '' K) := hK.image (by unfold f; fun_prop)
  have hs : ((f '' K) ∩ (lattice d : Set (Space d))).Finite := by
    change ((_ : Set (Space d)) ∩ (lattice d).toAddSubgroup).Finite
    have : DiscreteTopology (lattice d).toAddSubgroup := inferInstanceAs (DiscreteTopology (lattice d))
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hc.isBounded inferInstance
  have ht : {k : lattice d | mid θ h k () n ∈ K}.Finite := by
    refine Set.Finite.of_finite_image (f := ((↑) : lattice d → Space d))
      (hs.subset ?_) Subtype.coe_injective.injOn
    rintro _ ⟨k,hk,rfl⟩
    refine ⟨⟨_,hk,?_⟩,k.property⟩
    change (h/2)⁻¹ • ((point θ h n + (h/2) • (k:Space d)) - point θ h n) = _
    rw [add_sub_cancel_left,inv_smul_smul₀ (by positivity : h/2 ≠ 0)]
  exact ⟨ht.toFinset,fun k hk => hb k _ (fun h => hk (ht.mem_toFinset.mpr h))⟩

theorem op_column (b : Polar.Factor D) {n : lattice d} {s : Finset (lattice d)}
    (hs : ∀ k ∉ s, b.harmonics () (mid θ h k () n) k = 0) :
    b.op θ h (e () n) = ∑ k ∈ s, b.harmonics () (mid θ h k () n) k • e () (n+k) := by
  have he := (RapidModes.quant_summable θ h b.rapid).hasSum.mapL
    (ContinuousLinearMap.apply ℂ _ (e () n))
  have he' : (∑' k : lattice d, wave θ h k (mode b.harmonics k) (e () n)) =
      b.op θ h (e () n) := he.tsum_eq
  rw [← he',tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun k _ =>
      wave_apply θ h k (b.rapid.controlled.bounded k) () n
  intro k hk
  rw [wave_apply _ _ _ (b.rapid.controlled.bounded k),mode,hs k hk,zero_smul]

def kernel (φ : E × Space d → ℝ) (a : Arg E d → ℂ) (h : ℝ) (ξ : Space d) (x : E) :=
  cycle (φ (x,ξ) / h) * a (h,x,ξ)

theorem cycle_add (u v : ℝ) : cycle (u+v) = cycle u * cycle v := by
  simp [cycle,mul_add,Complex.exp_add]

theorem column_term (hφ : ContDiff ℝ ∞ φ) (a : Arg E d → ℂ) (b : Polar.Factor D)
    (hh : 0 < h) (θ : Offset d) (n k : lattice d) (x : E) :
    cycle (φ (x,point θ h n) / h) * summand φ a b k (h,x,point θ h n) =
      b.harmonics () (mid θ h k () n) k * kernel φ a h (point θ h (n+k)) x := by
  let p := (h,x,point θ h n)
  have hm : midway (slide k p) = mid θ h k () n := by
    change point θ h n + (1/2:ℝ) • (h • (k:Space d)) = point θ h n + (h/2) • (k:Space d)
    module
  have hs : source (slide k p) = (h,x,point θ h (n+k)) := by rw [point_add]; rfl
  have hv : φ (x,point θ h n) / h + increment φ (slide k p) k =
      φ (x,point θ h (n+k)) / h := by
    have he := shift_phase hφ k p
    change h * increment φ (slide k p) k =
      φ (x,point θ h n + h • (k:Space d)) - φ (x,point θ h n) at he
    rw [point_add,eq_div_iff hh.ne',add_mul,div_mul_cancel₀ _ hh.ne',
      mul_comm (increment φ _ _),he]
    ring
  rw [summand,oscillation,← mul_assoc,← cycle_add,hm,hs,hv,kernel]
  ring

theorem column_kernel (hφ : ContDiff ℝ ∞ φ) (a : Arg E d → ℂ) (b : Polar.Factor D)
    (hh : 0 < h) {n : lattice d} {s : Finset (lattice d)}
    (hs : ∀ k ∉ s, b.harmonics () (mid θ h k () n) k = 0) :
    kernel φ (shifted φ a b) h (point θ h n) =
      ∑ k ∈ s, b.harmonics () (mid θ h k () n) k • kernel φ a h (point θ h (n+k)) := by
  funext x
  rw [kernel,shifted,← tsum_mul_left,tsum_eq_sum (s := s),Finset.sum_apply]
  · exact Finset.sum_congr rfl fun k _ => column_term hφ a b hh θ n k x
  intro k hk
  rw [column_term hφ a b hh θ n k x,hs k hk,zero_mul]

end BerryTabor.PhaseShift
