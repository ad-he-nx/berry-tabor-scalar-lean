module

public import BerryTabor.CubePrincipal
public import Mathlib.Topology.UrysohnsLemma

public import Mathlib.Topology.UrysohnsLemma

@[expose] public section


/-! # Localizing a derivative bound in coefficient space

At a given good draw, the derivative bound persists on a neighborhood.
A continuous cutoff in the draw variable extends this family with the
same lower bound globally. The auxiliary extension agrees on a whole
neighborhood, which contains all sufficiently late blocks of redraws.
-/
noncomputable section
namespace BerryTabor.Cube
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core Principal axis partial₀)

variable {E : Type*} {Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] {f g : Z → E → ℝ}

lemma Joint.add (hf : Joint f) (hg : Joint g) (sf : ∀ z, ContDiff ℝ ∞ (f z))
    (sg : ∀ z, ContDiff ℝ ∞ (g z)) : Joint (fun z => f z + g z) := by
  intro k
  have he (z : Z) (x : E) :
      iteratedFDeriv ℝ k (f z + g z) x =
        iteratedFDeriv ℝ k (f z) x + iteratedFDeriv ℝ k (g z) x :=
    iteratedFDeriv_add_apply ((sf z).contDiffAt.of_le (by simp))
      ((sg z).contDiffAt.of_le (by simp))
  simp_rw [he]
  exact (hf k).add (hg k)

lemma Joint.smul (hf : Joint f) (sf : ∀ z, ContDiff ℝ ∞ (f z))
    {u : Z → ℝ} (hu : Continuous u) : Joint fun z => u z • f z := by
  intro k
  have he (z : Z) (x : E) :
      iteratedFDeriv ℝ k (u z • f z) x = u z • iteratedFDeriv ℝ k (f z) x :=
    iteratedFDeriv_const_smul_apply ((sf z).contDiffAt.of_le (by simp))
  simp_rw [he]
  exact (hu.comp continuous_fst).smul (hf k)


variable {d : ℕ} {F : Z → Point d → ℝ} {ξ : Z}

def Increasing (f : Point d → ℝ) : Prop := ∀ x ∈ core 0 1, 0 < partial₀ f x

lemma uniform_lower (hs : ∀ z, ContDiff ℝ ∞ (F z)) (hj : Joint F)
    (hp : Increasing (F ξ)) :
    ∃ m : ℝ, 0 < m ∧ ∃ V ∈ 𝓝 ξ, IsOpen V ∧
      ∀ z ∈ V, ∀ x ∈ core 0 1, m ≤ partial₀ (F z) x := by
  obtain ⟨m,hm,hlo⟩ := min_deriv (hs ξ) hp
  have hc : Continuous (fun w : Z × Point d => partial₀ (F w.1) w.2) :=
    hj.derivative.continuous.clm_apply continuous_const
  have hv : ({ξ} : Set Z) ×ˢ core (0 : Point d) 1 ⊆
      {w : Z × Point d | m < partial₀ (F w.1) w.2} := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    change z = ξ at hz
    subst z
    exact (show m < 2*m by linarith).trans_le (hlo x hx)
  obtain ⟨V,W,hV,_,he,hW,hu⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc (isOpen_lt continuous_const hc) hv
  exact ⟨m,hm,V,hV.mem_nhds (he (mem_singleton _)),hV, fun z hz x hx =>
    (show m < partial₀ (F z) x from hu (a := (z,x)) ⟨hz,hW hx⟩).le⟩

lemma partial_mix (f g : Point d → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (t : ℝ) (x : Point d) :
    partial₀ (t • f + (1-t) • g) x = t * partial₀ f x + (1-t) * partial₀ g x := by
  have h := ((((hf.differentiable (by simp)) x).hasFDerivAt.const_smul t).add
    (((hg.differentiable (by simp)) x).hasFDerivAt.const_smul (1-t))).fderiv
  unfold partial₀
  rw [h,add_apply]
  rfl


theorem local_principal [CompactSpace Z] [T2Space Z] (hs : ∀ z, ContDiff ℝ ∞ (F z))
    (hj : Joint F) (hp : Increasing (F ξ)) :
    ∃ G : Principal d Z, G.F =ᶠ[𝓝 ξ] F := by
  obtain ⟨m,hm,V,hV,hVo,hlo⟩ := uniform_lower hs hj hp
  obtain ⟨W,hW,hWc,hWV⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨u,hu,hw,hb⟩ := exists_continuous_zero_one_of_isClosed hVo.isClosed_compl hWc
    (Set.disjoint_left.mpr fun _ hz h => hz (hWV h))
  let M := fun z => u z • F z + (1 - u z) • F ξ
  have sl (z : Z) : ContDiff ℝ ∞ (u z • F z) := (hs z).const_smul (u z)
  have sr (z : Z) : ContDiff ℝ ∞ ((1-u z) • F ξ) := (hs ξ).const_smul (1-u z)
  have sc (z : Z) : ContDiff ℝ ∞ (M z) := (sl z).add (sr z)
  have hc : Joint (fun _ : Z => F ξ) :=
    fun k => ((hs ξ).continuous_iteratedFDeriv (by simp)).comp continuous_snd
  have hmj : Joint M := (hj.smul hs u.continuous).add
    (hc.smul (fun _ => hs ξ) (continuous_const.sub u.continuous)) sl sr

  have lower (z : Z) (x : Point d) (hx : x ∈ core 0 1) : m ≤ partial₀ (M z) x := by
    unfold M
    rw [partial_mix _ _ (hs z) (hs ξ)]
    have hy := hlo ξ (mem_of_mem_nhds hV) x hx
    by_cases hz : z ∈ V
    · nlinarith [hlo z hz x hx, (hb z).1, (hb z).2]
    · have hzero : u z = 0 := hu hz
      simpa only [hzero,zero_mul,zero_add,sub_zero,one_mul] using hy
  refine ⟨Principal.ofCompact M (fun z => (sc z).of_le (by simp)) hmj.continuous
    hmj.derivative.continuous hmj.derivative.derivative.continuous hm lower, ?_⟩
  change M =ᶠ[𝓝 ξ] F
  filter_upwards [hW] with z hz
  have hone : u z = 1 := hw hz
  simp [M,hone]

end BerryTabor.Cube

