module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section


/-! # Removing a caustic by a small symplectic shear

For a Lagrangian frame (A,B), the projection A + tB is nonsingular
for every sufficiently small nonzero t. In particular the construction
does not require the torus to project immersively to configuration space.
-/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


variable [FiniteDimensional ℝ V]

theorem shear (A B : V →L[ℝ] V)
    (hi : ∀ v, A v = 0 → B v = 0 → v = 0)
    (hs : ∀ v w, ⟪A v,B w⟫ = ⟪B v,A w⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v : V, A v + t • B v = 0 → v = 0 := by
  let K := sphere (0:V) 1 ∩ ⋂ w : V, ⋂ _ : A w = 0, {v : V | ⟪B v,B w⟫ = 0}
  have hk : IsCompact K := by
    refine (isCompact_sphere _ _).inter_right (isClosed_iInter fun w =>
      isClosed_iInter fun _ => ?_)
    exact isClosed_eq (B.continuous.inner continuous_const) continuous_const
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ K, A v + t • B v ≠ 0 := by
    apply hk.eventually_forall_of_forall_eventually (P := fun t v => A v + t • B v ≠ 0)
    intro w hw
    have hc : Continuous (fun z : ℝ × V => A z.2 + z.1 • B z.2) :=
      (A.continuous.comp continuous_snd).add (continuous_fst.smul (B.continuous.comp continuous_snd))

    have h : A w + (0:ℝ) • B w ≠ 0 := by
      simp only [zero_smul,add_zero]
      intro h
      have hb : ⟪B w,B w⟫ = 0 := mem_iInter.mp (mem_iInter.mp hw.2 w) h
      have he := hi _ h (inner_self_eq_zero.mp hb)
      have := hw.1
      simp [he] at this
    exact hc.continuousAt.eventually_ne h
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht (hp : 0 < t)
  intro v hv
  by_contra hn
  let w := ‖v‖⁻¹ • v
  have hw : A w + t • B w = 0 := by
    dsimp [w]
    rw [map_smul,map_smul,smul_comm t,← smul_add,hv,smul_zero]
  apply ht w _ hw
  refine ⟨?_,mem_iInter.mpr fun y => mem_iInter.mpr fun hy => ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm hn
  · change ⟪B w,B y⟫ = 0
    have hu := congrArg (fun z => ⟪z,B y⟫) hw
    simp only [inner_add_left,hs w y,hy,inner_zero_right,zero_add,real_inner_smul_left,
      inner_zero_left] at hu
    exact (mul_eq_zero.mp hu).resolve_left hp.ne'

end BerryTabor.Canonical
