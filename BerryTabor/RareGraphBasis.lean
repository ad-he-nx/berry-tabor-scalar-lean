module

public import BerryTabor.RareGraph

@[expose] public section


/-!
# Discrete eigenvalue enumeration from semibounded graph estimates
-/

open Filter Set Topology

noncomputable section

namespace BerryTabor.Toroidal

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] {P : Y →ₗ.[ℂ] Y} {m c : ℝ} {K : Y →L[ℂ] Y}

theorem Semibounded.discrete (hm : Semibounded P m) (hr : Inverts P c K) :
    Nonempty (DiscreteBasis P) := by
  obtain ⟨ι,b,q,hb⟩ := hr.realBasis
  have he (i : ι) : m ≤ q i := by
    obtain ⟨hx,hx'⟩ := hb i
    have hh := hm ⟨b i,hx⟩
    change m * ‖b i‖^2 ≤ (inner ℂ (b i) (P ⟨_,hx⟩)).re at hh
    rw [hx',inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one] at hh
    simpa using hh
  refine ⟨⟨ι,b,q,fun i => (hb i).choose,fun i => (hb i).choose_spec,fun R => ?_⟩⟩
  refine (hr.finite_window b q hb (max R (-m))).subset ?_
  intro i hi
  exact abs_le.mpr ⟨(neg_le.mp (le_max_right R (-m))).trans (he i),
    le_trans hi (le_max_left _ _)⟩

structure CompactGraph (P : Y →ₗ.[ℂ] Y) : Prop where
  selfAdjoint : IsSelfAdjoint P
  lower : ∃ m : ℝ, Semibounded P m
  compact : IsCompactOperator (graphProjection P)

theorem CompactGraph.discrete (hp : CompactGraph P) : Nonempty (DiscreteBasis P) := by
  obtain ⟨m,hm⟩ := hp.lower
  obtain ⟨K,hK⟩ := hm.resolvent hp.selfAdjoint hp.compact
  exact hm.discrete hK

theorem DiscreteFamily.of_graph {Q : ℝ → Y →ₗ.[ℂ] Y}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, CompactGraph (Q t)) : DiscreteFamily Q :=
  h.mono fun _ ht => ⟨ht.selfAdjoint,ht.discrete⟩

end BerryTabor.Toroidal
