module

public import BerryTabor.CanonicalAngleFourier

@[expose] public section


/-! # Localizing the two-mode formula to one angle change -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

def joinPair (u : Input m × Input m) : Actions m :=
  ((u.1.1,u.1.2.2.2,u.2.2.2.2),u.1.2.2.1)

theorem compact_join {b : Input m → ℂ}
    (ka : HasCompactSupport a) (kc : HasCompactSupport c)
    (hb : ∀ u, (∀ v, weight a c t (u,v) = 0) → b u = 0) :
    tsupport (rotate b) ⊆ joinPair '' (tsupport a ×ˢ tsupport c) := by
  apply closure_minimal _ ((ka.prod kc).image (show Continuous joinPair by
    unfold joinPair; fun_prop)).isClosed
  rintro ⟨⟨h,I,J⟩,η⟩ hh
  have hn : ¬ ∀ v, weight a c t ((h,η,I,J),v) = 0 := fun hv => hh (hb _ hv)
  obtain ⟨⟨v,x⟩,hv⟩ := not_forall.mp hn
  have h₁ : a (h,x,η,I) ≠ 0 := fun h' => hv (by simp [weight,h'])
  have h₂ : c (h,x,η - t • v,J) ≠ 0 := right_ne_zero_of_mul hv
  exact ⟨((h,x,η,I),h,x,η-t • v,J),⟨subset_closure h₁,subset_closure h₂⟩,rfl⟩

end BerryTabor.Canonical
