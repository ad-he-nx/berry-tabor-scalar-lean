module

public import BerryTabor.RareRapidLocalOps

@[expose] public section


/-!
# Shrinking an arbitrary physical action cutoff

Choose a smooth cutoff supported where both the old cutoff is one and
the two Weyl expansions agree. The new diagonal multiplier factors
through the old one. This construction is made before taking any
semiclassical limit and is independent of the lattice shifts.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Symbol

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {K : ℕ}

section

variable [FiniteDimensional ℝ E]

theorem smooth_smaller {S U : Set E} (hS : IsCompact S) (hU : ∀ x ∈ S, U ∈ 𝓝 x) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ S, χ =ᶠ[𝓝 x] 1 := by
  obtain ⟨V,hV,hSV,hVU,hc⟩ := exists_open_between_and_isCompact_closure hS isOpen_interior
    (show S ⊆ interior U from fun x hx => mem_interior_iff_mem_nhds.mpr (hU x hx))
  obtain ⟨f,hf,hs,hr⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨a,ha,hl⟩ := hS.exists_forall_le' hs.continuous.continuousOn
    (a := 0) (fun x hx => lt_of_le_of_ne (hr (mem_range_self x)).1
      (Ne.symm (show f x ≠ 0 from (hf.symm ▸ hSV hx : x ∈ Function.support f))))
  let g : ℝ → ℝ := fun t => Real.smoothTransition (2*t/a)
  have hg : g 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
  have hfc : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    rwa [hf]
  refine ⟨g ∘ f,?_,hfc.comp_left hg,?_,?_⟩
  · have hg' : ContDiff ℝ ∞ g :=
      Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 2*t/a))
    exact hg'.comp hs
  · refine (tsupport_comp_subset hg f).trans ?_
    rw [tsupport,hf]
    exact hVU.trans interior_subset
  · intro x hx
    have hlt : a/2 < f x := (half_lt_self ha).trans_le (hl _ hx)
    filter_upwards [hs.continuous.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ ha).mpr (by
      change a/2 < f y at hy
      linarith))

theorem shrink {S : Set E} (hS : IsCompact S) {p q : ℕ → Modes Unit E L}
    {ψ : E → ℝ} (hψ : ∀ x ∈ S, ψ =ᶠ[𝓝 x] 1)
    (hpq : ∀ x ∈ S, ∀ i < K, AgreeAt () () x (p i) (q i)) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x ∈ S, χ =ᶠ[𝓝 x] 1) ∧
      (∀ x ∈ tsupport χ, ψ x = 1) ∧
      ∀ x ∈ tsupport χ, ∀ i < K, AgreeAt () () x (p i) (q i) := by
  let U := {x | ψ x = 1 ∧ ∀ i ∈ Finset.range K, AgreeAt () () x (p i) (q i)}
  have hu (x) (hx : x ∈ S) : U ∈ 𝓝 x := by
    refine inter_mem (hψ _ hx) ((eventually_all_finset _).mpr ?_)
    exact fun i hi => eventually_eventually_nhds.mpr (hpq x hx i (Finset.mem_range.mp hi))
  obtain ⟨χ,hs,hc,ht,he⟩ := smooth_smaller hS hu
  exact ⟨χ,hs,hc,he,fun _ hx => (ht hx).1,fun _ hx _ hi => (ht hx).2 _ (Finset.mem_range.mpr hi)⟩

end

def shape (K : ℕ) (χ : J → E → ℝ) : J → E → ℝ :=
  fun j x => 1-(1-χ j x)^K

omit [InnerProductSpace ℝ E] in
theorem shape_support (χ : J → E → ℝ) (K : ℕ) (j : J) :
    tsupport (shape K χ j) ⊆ tsupport (χ j) :=
  tsupport_comp_subset (g := fun t : ℝ => 1-(1-t)^K) (by simp) _

omit [InnerProductSpace ℝ E] in
theorem shape_compact {χ : J → E → ℝ} (hc : ∀ j, HasCompactSupport (χ j))
    (K : ℕ) (j : J) : HasCompactSupport (shape K χ j) :=
  (hc j).comp_left (g := fun t : ℝ => 1-(1-t)^K) (by simp)

theorem shape_smooth {χ : J → E → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (χ j))
    (K : ℕ) (j : J) : ContDiff ℝ ∞ (shape K χ j) :=
  contDiff_const.sub ((contDiff_const.sub (hs j)).pow K)

variable [Fintype J] (θ : ℝ → J → E) {χ : J → E → ℝ}
    (hs : ∀ j, ContDiff ℝ ∞ (χ j)) (hc : ∀ j, HasCompactSupport (χ j))

include hs hc

theorem actionCut_eq (K : ℕ) :
    actionCut (L := L) θ K χ = diagonal θ (shape K χ) := by
  funext h
  apply ext_basis
  intro j n
  exact (actionCut_apply θ hs hc K h j n).trans
    (Weyl.principal_diag θ (Nice.principal L (shape_smooth hs K) (shape_compact hc K)) h j n).symm

theorem actionCut_bound (K : ℕ) :
    Remainder 0 (actionCut (L := L) θ K χ) := by
  rw [actionCut_eq θ hs hc]
  exact Toroidal.quant_bound θ (Nice.principal L (shape_smooth hs K) (shape_compact hc K))

theorem diagonal_actionCut {ψ : J → E → ℝ} (hs' : ∀ j, ContDiff ℝ ∞ (ψ j))
    (hc' : ∀ j, HasCompactSupport (ψ j)) (he : ∀ j x, x ∈ tsupport (χ j) → ψ j x = 1)
    (K : ℕ) (h : ℝ) :
    (diagonal (L := L) θ ψ h).comp (actionCut θ K χ h) = actionCut θ K χ h := by
  apply ext_basis
  intro j n
  rw [ContinuousLinearMap.comp_apply,actionCut_apply θ hs hc,map_smul]
  unfold diagonal
  rw [Weyl.principal_diag θ (Nice.principal L hs' hc')]
  by_cases hx : h • ((n:E) + θ h j) ∈ tsupport (χ j)
  · rw [he _ _ hx,Complex.ofReal_one,one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

end BerryTabor.Toroidal.RapidModes
