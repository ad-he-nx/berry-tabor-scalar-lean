module

public import BerryTabor.DivisionKernel

@[expose] public section


/-! # Support of the two quotients and of the lowered amplitude -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Stationary MeasureTheory Filter Set Topology Critical
open scoped ContDiff

variable {d : ℕ} {S : E d × E d → ℝ} {t : ℝ} {a : Domain d → ℂ}
    {K : Set (Slice d)}

theorem spaceCoeff_zero (S : E d × E d → ℝ) (t : ℝ)
    (hk : IsClosed K) (h : ∀ p : Domain d, row p ∉ K → a p = 0)
    {p : Domain d} (hp : row p ∉ K) :
    spaceCoeff S t a p = 0 := by
  let v := gradient (exponent S t) p.2
  have he (r : ℝ) : spatial S t a =ᶠ[𝓝 (p,r • v)] 0 := by
    filter_upwards [(row_cont.comp continuous_fst).continuousAt.preimage_mem_nhds
      (hk.isOpen_compl.mem_nhds hp)] with w hw
    apply h
    simpa only [row,point_row] using (show row w.1 ∉ K from hw)
  have hz (r : ℝ) : Hadamard.fiber (spatial S t a) ((p,v),r) = 0 := by
    change (fderiv ℝ (spatial S t a) (p,r • v)).comp _ = _
    rw [(he r).fderiv_eq]
    simp
  change (∫ r : ℝ in Ioc 0 1, Hadamard.fiber (spatial S t a) ((p,v),r)) = 0
  simp [hz]

theorem timeCoeff_zero (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) (ha : ContDiff ℝ ∞ a)
    (hz : ZeroOnCritical (exponent S t) a)
    (hk : IsClosed K) (h : ∀ p : Domain d, row p ∉ K → a p = 0)
    {p : Domain d} (hp : row p ∉ K) :
    timeCoeff S t a p = 0 := by
  by_cases hu : p.1 = 0
  · have he : temporal S t a =ᶠ[𝓝 (p.2,p.1)] 0 := by
      have hh : Continuous (fun w : Coords d × ℝ => row (w.2,w.1)) :=
        row_cont.comp (continuous_snd.prodMk continuous_fst)
      filter_upwards [hh.continuousAt.preimage_mem_nhds
        (hk.isOpen_compl.mem_nhds hp)] with w hw
      apply h
      simpa only [row,point_row] using (show row (w.2,w.1) ∉ K from hw)
    have hv (r : ℝ) : Hadamard.fiber (temporal S t a) ((p.2,p.1),r) = 0 := by
      have hr : r • p.1 = p.1 := by rw [hu,smul_zero]
      change (fderiv ℝ (temporal S t a) (p.2,r • p.1)).comp _ = _
      rw [hr,he.fderiv_eq]
      simp
    unfold timeCoeff Hadamard.quotient Hadamard.average
    simp [hv]
  exact (smul_eq_zero.mp ((timeCoeff_eq hs ht ha hz p).trans
    (h _ (by simpa only [row,point_row] using hp)))).resolve_left hu

end BerryTabor.Canonical.Division
