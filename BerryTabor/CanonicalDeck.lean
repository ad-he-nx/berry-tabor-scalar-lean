module

public import BerryTabor.CanonicalPatch
public import BerryTabor.CanonicalLiouville
public import BerryTabor.CanonicalPeriods

@[expose] public section


/-! # Local generating functions fixed by a single primitive on the cover

The primitive is evaluated before passing to mixed coordinates. This fixes
the additive constants of independent patch constructions. Near the source
of each patch the same formula also works at singular projections.
-/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology IntegralActions Toroidal
open Rare.Box (Label)
open scoped ContDiff RealInnerProductSpace

namespace Deck
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Pull back the generating function to (angle,action) variables. -/
def lifted (F : V × V → ℝ) (p : V × V → V) (t : ℝ) (x : V × V) :=
  F x + ⟪x.1,x.2⟫ + t/2 * ⟪p x,p x⟫

variable {q p : V × V → V} {F : V × V → ℝ} {t : ℝ}
    {z : V × V → V × V} {y x : V × V}

theorem differential (hi : InverseAt q p t z y)
    (hf : HasFDerivAt F (liouville q p (z y)) (z y)) :
    HasFDerivAt (lifted F p t ∘ z) (form p z y) y := by
  have hp := (hi.2.1.2.1.differentiableAt (by simp)).hasFDerivAt
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := z y)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := z y)
  have hu := (hf.add (hx.inner ℝ hy)).add ((hp.inner ℝ hp).const_mul (t/2))
  have hd := hu.comp y (hi.1.differentiableAt (by simp)).hasFDerivAt
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  let w := fderiv ℝ z y v
  let b := fderiv ℝ p (z y) w
  have he : (fderiv ℝ q (z y) w + t • b,w.2) = v := hi.2.2.2 v
  change liouville q p (z y) w + (⟪(z y).1,w.2⟫ + ⟪w.1,(z y).2⟫) +
    t/2 * (⟪p (z y),b⟫ + ⟪b,p (z y)⟫) = ⟪p (z y),v.1⟫ + ⟪(z y).1,v.2⟫
  rw [liouville_apply,← congrArg Prod.fst he,← congrArg Prod.snd he]
  simp only [inner_add_right,real_inner_smul_right,real_inner_comm b (p (z y)),
    real_inner_comm w.1 (z y).2]
  ring

theorem generated (hi : ∀ᶠ u in 𝓝 y, InverseAt q p t z u ∧
    HasFDerivAt F (liouville q p (z u)) (z u)) :
    GeneratedAt q p t z (lifted F p t ∘ z) y := by
  have hh := hi.self_of_nhds
  refine ⟨hh.1,contDiffAt_infty.mpr (fun n => ?_),differential hh.1 hh.2⟩
  have hn : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) (lifted F p t ∘ z) y :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨form p z,
      ⟨_,hi,fun _ hu => differential hu.1 hu.2⟩,contDiffAt_infty.mp hh.1.smooth n⟩
  exact hn.of_le (le_self_add)

def Aligned (G : Patch q p x t) (F : V × V → ℝ) : Prop :=
  ∀ y ∈ G.D, G.S y = lifted F p t (G.z y)

theorem aligned_patches [FiniteDimensional ℝ V]
    (h : ∀ᶠ u in 𝓝 x, CanonicalAt q p u)
    (hf : ∀ᶠ u in 𝓝 x, HasFDerivAt F (liouville q p u) u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ G : Patch q p x t, Aligned G F := by
  filter_upwards [projection h,self_mem_nhdsWithin] with t hi (ht : 0 < t)
  obtain ⟨z,hl,hr⟩ := hi
  have hz : Tendsto z (𝓝 (project q p t x)) (𝓝 x) := by
    have hh := hr.self_of_nhds.1.continuousAt.tendsto
    rwa [hl.self_of_nhds] at hh
  have hg := (eventually_eventually_nhds.mpr (hr.and (hz.eventually hf))).mono
    (fun _ hu => generated hu)
  obtain ⟨S,hs,he⟩ := smooth_extension (hg.mono fun _ h => h.2.1)
  have hh : ∀ᶠ y in 𝓝 (project q p t x),
      GeneratedAt q p t z S y ∧ S y = lifted F p t (z y) := by
    filter_upwards [hg,eventually_eventually_nhds.mpr he] with y hy hey
    have hE : S =ᶠ[𝓝 y] lifted F p t ∘ z := hey
    exact ⟨⟨hy.1,hs.contDiffAt,hy.2.2.congr_of_eventuallyEq hey⟩,hE.eq_of_nhds⟩
  obtain ⟨D,hD,ho,hx⟩ := mem_nhds_iff.mp hh
  exact ⟨⟨⟨ht,z,S,hl,hh.mono fun _ h => h.1⟩,hs,D,ho,hx,fun _ hu => (hD hu).1⟩,
    fun _ hu => (hD hu).2⟩

end Deck
end BerryTabor.Canonical
