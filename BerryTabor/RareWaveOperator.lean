module

public import BerryTabor.RareWaveProduct
public import BerryTabor.WeylBase
public import BerryTabor.MatchingWaveAlgebra

@[expose] public section


/-!
# Uniform operator norm remainder for a pair of angular frequencies

The coefficient error acts by a single weighted shift. Its operator norm
is bounded by the supremum of the coefficient at the midpoints.
-/

open Filter Set Topology

noncomputable section

namespace BerryTabor.Toroidal
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} (θ : ℝ → J → E) {f g : J → E → ℂ}

lemma wave_sub_sum {ι : Type*} (h : ℝ) (k : L) (s : Finset ι)
    (u : ι → ℝ) (F : ι → J → E → ℂ) (hf : Bounded f)
    (hF : ∀ i, Bounded (F i))
    (hr : Bounded (fun j x => f j x - ∑ i ∈ s, u i • F i j x)) :
    wave θ h k f - ∑ i ∈ s, u i • wave θ h k (F i) =
      wave θ h k (fun j x => f j x - ∑ i ∈ s, u i • F i j x) := by
  apply ext_basis
  intro j n
  rw [sub_apply,sum_apply,
    wave_apply θ h k hf,wave_apply θ h k hr,sub_smul,Finset.sum_smul]
  simp only [smul_apply,fun i => wave_apply θ h k (hF i),smul_assoc]

theorem wave_compose [Fintype J] (k l : L) (K : ℕ) (hf : Good f) (hg : Good g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ‖wave θ h k f * wave θ h l g - ∑ i ∈ Finset.range K, h^i •
        wave θ h (k+l) (term f g (k:E) (l:E) i)‖ ≤ C*h^K := by
  obtain ⟨C,hC,hc⟩ := hf.taylor_pos hg (k:E) (l:E) K
  refine ⟨C,hC,fun h hh => ?_⟩
  have hb : Bounded (convolution f g (k:E) (l:E) h) :=
    hf.bounded.product hg.bounded _ _
  rw [wave_mul θ h k l hf.bounded hg.bounded]
  erw [wave_sub_sum θ h (k+l) (Finset.range K) (fun i => h^i)
    (term f g (k:E) (l:E)) hb (fun i => (hf.term_good hg _ _ i).bounded) ⟨_,hc h hh⟩]
  exact wave_norm_le θ h (k+l) (mul_nonneg hC (pow_nonneg hh.le _)) (hc h hh)

end BerryTabor.Toroidal
