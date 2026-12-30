module

public import BerryTabor.RephaseFootprint
public import BerryTabor.LocalCut

@[expose] public section


/-!
# Smooth splitting of one column at the points of contact

The auxiliary partition is applied to a mask before multiplication by
the original amplitude. Every summand and the remainder therefore vanish
wherever the original amplitude vanishes, including its interior zeros.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff
variable {d : ℕ} {q p : E d × E d → E d}
    {t : ℝ} {a : E d × E d} {G : Patch q p a t} {W : Window G}

def weight (b : W.Column) {f : Input d → ℂ} (hf : ContDiff ℝ ∞ f) : W.Column where
  a := f * b.a
  smooth := hf.mul b.smooth
  compact := b.compact.mul_left
  inside := tsupport_mul_subset_right.trans b.inside

theorem split_column (b : W.Column) {K : Set (Input d)} (hk : IsClosed K)
    {O : Input d → Set (Input d)} (ho : ∀ u ∈ K, O u ∈ 𝓝 u) :
    ∃ (n : ℕ) (y : Fin n → Input d) (f : Fin n → W.Column) (r : W.Column),
      (∀ i, y i ∈ K) ∧ (∀ i, tsupport (f i).a ⊆ O (y i)) ∧ tsupport r.a ⊆ tsupport b.a ∧
      (∀ u, r.a u ≠ 0 → b.a u ≠ 0 ∧ u ∉ K) ∧
      ∀ u, b.a u = r.a u + ∑ i, (f i).a u := by
  obtain ⟨χ,hχ,hc,_,he⟩ := Critical.smooth_mask b.compact (U := univ) (fun _ _ => univ_mem)
  let m (u : Input d) := (χ u : ℂ)
  have hm : ContDiff ℝ ∞ m := Complex.ofRealCLM.contDiff.comp hχ
  have hm' : HasCompactSupport m := hc.comp_left Complex.ofReal_zero
  obtain ⟨n,y,v,z,hy,hv,hz,_,_,hK,h⟩ :=
    LocalCut.split (R := fun u => u ∈ K) (O := O) hm hm' hk (fun u _ => ho u)
  refine ⟨n,y,fun i => weight b (hv i).1,weight b hz,
    fun i => (hy i).2,fun i =>
      tsupport_mul_subset_left.trans ((hv i).2.2.trans inter_subset_left),
    tsupport_mul_subset_right,fun u hu => ⟨right_ne_zero_of_mul hu,
      hK u (subset_closure (left_ne_zero_of_mul hu))⟩,?_⟩
  intro u
  have hh : m u * b.a u = b.a u := by
    by_cases hn : b.a u = 0
    · rw [hn,mul_zero]
    have h₁ : χ u = 1 := (he _ (subset_closure hn)).self_of_nhds
    simp [m,h₁]
  conv_lhs => rw [← hh,h,Pi.add_apply,Finset.sum_apply,add_mul,Finset.sum_mul]
  rfl

end BerryTabor.Canonical.Transport.Rephase
