module

public import BerryTabor.UnitySmoothInputs

@[expose] public section


/-!
# The scalar error estimate is sufficient for the local equation

On smooth compactly supported inputs the defect is linear because both
the physical operator and the Fourier integral are linear. Its given
norm bound extends it to a bounded operator on the Hilbert space.
-/

noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary Set Filter Topology MeasureTheory IntegralActions Function
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {a : E d × E d → ℂ} {ρ : Cut (E d)} {h : ℝ}
    {X M : Type} [MeasurableSpace M] {m : Measure M}
    {U : Source m d X} {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}


open Tail

def TestError (U : Source m d X) (Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (ρ : Cut (E d)) (h : ℝ) (a : E d × E d → ℂ) (B : ℝ) :=
  ∀ u : Amp d, tsupport (u : E d → ℂ) ⊆ tsupport ρ.val →
    ∃ (hi : MemLp (Tail.action a h u) 2 volume) (v : (Q h).domain),
      (v : Lp ℂ 2 m) = U.insert (u.toLp 2) ∧
      ‖Q h v - U.insert (hi.toLp _)‖ ≤ B * ‖(u.toLp 2 : PhysicalSpace d)‖

theorem TestError.localEquation {B : ℝ} (he : TestError U Q ρ h a B)
    (hB : 0 ≤ B) (ha : HasTemperateGrowth a) :
    ∃ R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m,
      ‖R‖ ≤ B ∧ LocalEquation U Q ρ h a R := by
  choose hi v hv hD using fun u : inputs ρ => he u.val u.property
  have he' (u : inputs ρ) : (v u : Lp ℂ 2 m) = U.insert (inputMap ρ u) := hv _
  let J : inputs ρ →ₗ[ℂ] (Q h).domain := {
    toFun := v
    map_add' u w := by
      apply Subtype.ext
      change (v (u+w) : Lp ℂ 2 m) = (v u : Lp ℂ 2 m) + (v w : Lp ℂ 2 m)
      rw [he',he',he',map_add,map_add]
    map_smul' c u := by
      apply Subtype.ext
      change (v (c • u) : Lp ℂ 2 m) = c • (v u : Lp ℂ 2 m)
      rw [he',he',map_smul,map_smul] }
  let D := (Q h).toFun.comp J - U.insert.toLinearMap.comp (testOutput ρ h a ha hi)
  have hd : ∀ u, ‖D u‖ ≤ B * ‖inputMap ρ u‖ := hD
  obtain ⟨R,hR,hr⟩ := Unity.hilbert_extension (inputMap ρ) D hB hd
  refine ⟨R,hR,fun u hu => ?_⟩
  let w : inputs ρ := ⟨u,hu⟩
  refine ⟨hi w,(Q h).mem_graph_iff.mpr ⟨v w,hv _,?_⟩⟩
  change Q h (v w) = U.insert ((hi w).toLp _) + R (inputMap ρ w)
  rw [hr]
  exact (add_sub_cancel _ _).symm

theorem LocalEquation.testError {B : ℝ}
    {R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m}
    (he : LocalEquation U Q ρ h a R) (hR : ‖R‖ ≤ B) :
    TestError U Q ρ h a B := by
  intro u hu
  obtain ⟨hi,hg⟩ := he u hu
  obtain ⟨v,hv,hv'⟩ := (Q h).mem_graph_iff.mp hg
  refine ⟨hi,v,hv,?_⟩
  change Q h v = U.insert (hi.toLp _) + R (u.toLp 2) at hv'
  rw [hv',add_sub_cancel_left]
  exact R.le_of_opNorm_le hR _

end BerryTabor.Canonical.Transport.Plane
