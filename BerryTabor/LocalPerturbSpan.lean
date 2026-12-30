module

public import BerryTabor.SpanFrameMixed

@[expose] public section


/-! # Finite-order stability of the sample spanning test -/
noncomputable section
namespace BerryTabor.Polar
open Set Filter Topology MeasureTheory IntegralActions Toroidal Symbol

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {d N k : ℕ} {D : Set (Space d)} {θ : Offset d}
    {A L V : Map (State d) Y}

theorem SampleSpan.perturb (h : SampleSpan k D θ A V) (hle : k ≤ N)
    (hv : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : lattice d,
      ‖L h (e () n) - V h (e () n)‖ ≤ K * h^N) : SampleSpan k D θ A L := by
  obtain ⟨K,hK,hr⟩ := hv
  intro x hx
  obtain ⟨n,hn,b,v,C,hC,hb⟩ := h x hx
  refine ⟨n,hn,b,v,K+C,add_nonneg hK hC,?_⟩
  filter_upwards [hr,hb,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with t ht he (hp : 0 < t) (hl : t < 1)
  refine ⟨he.1.trans (le_add_of_nonneg_left hK),?_⟩
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (V t (e () (n t))) _).trans
    (add_le_add ((ht _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hl.le hle) hK)) he.2)

end BerryTabor.Polar
