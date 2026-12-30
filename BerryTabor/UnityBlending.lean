module

public import BerryTabor.UnityEuclidean

@[expose] public section


/-!
# An ellipticity-preserving periodic extension

Outside a slightly larger region interpolate with the value at one fixed
spatial point. The extension is constant in space across the cell boundary.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

open Stationary
variable {q : ℝ → E d → E d → ℂ} {O V : Set (E d)} {o : Point d}

namespace EuclideanEstimates


structure Frame (V O : Set (E d)) (o : Point d) where
  center : Point d
  base : (coord d).symm center ∈ O
  mask : Point d → ℝ
  smooth : ContDiff ℝ ∞ mask
  compact : HasCompactSupport mask
  range : ∀ y, mask y ∈ Icc 0 1
  region : ∀ y ∈ tsupport mask, (coord d).symm y ∈ O
  one : ∀ x ∈ V, mask (coord d x) = 1
  inside : O ⊆ interior (cell o)

theorem frame (hc : IsCompact (closure V)) (hv : closure V ⊆ O)
    (ho : IsOpen O) (hi : O ⊆ interior (cell o)) (hne : O.Nonempty) :
    Nonempty (Frame V O o) := by
  let K := coord d '' closure V
  have hk : IsCompact K := hc.image (coord d).continuous
  have hs : K ⊆ (coord d).symm ⁻¹' O := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using hv hx
  obtain ⟨W,hw,hkw,hwo,hc'⟩ := exists_open_between_and_isCompact_closure hk
    (ho.preimage (coord d).symm.continuous) hs
  obtain ⟨u,hu,hr,hf,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hw hk.isClosed hkw
  obtain ⟨x,hx⟩ := hne
  have ht : tsupport u = closure W := congrArg closure hf
  refine ⟨⟨coord d x,by simpa using hx,u,hu,show IsCompact (tsupport u) from ht.symm ▸ hc',
    fun y => hr ⟨y,rfl⟩,fun y hy => hwo ?_,fun z hz => (he _).mp ⟨z,subset_closure hz,rfl⟩,
    hi⟩⟩
  rwa [← ht]

namespace Frame

variable (W : Frame V O o)

def blend (u : Point d → ℂ) (y : Point d) :=
  u W.center + (W.mask y : ℂ) * (u y - u W.center)

def extend (u : Point d → ℂ) (t : Angle d) :=
  W.blend u (coord d (rep o t))

def lift (u : Point d → ℂ) := W.extend u ∘ project

theorem at_torus (u : Point d → ℂ) {x : E d} (hx : x ∈ V) :
    W.extend u (torus x) = u (coord d x) := by
  have hs : coord d x ∈ tsupport W.mask :=
    subset_closure (show W.mask (coord d x) ≠ 0 by rw [W.one _ hx]; exact one_ne_zero)
  have he := W.region _ hs
  rw [ContinuousLinearEquiv.symm_apply_apply] at he
  rw [extend,rep_torus (interior_subset (W.inside he)),blend,W.one _ hx,
    Complex.ofReal_one,one_mul,add_sub_cancel]

theorem sub (u v : Point d → ℂ) : W.lift u - W.lift v = W.lift (u-v) := by
  funext y
  simp only [lift,extend,comp_apply,Pi.sub_apply,blend]
  ring

theorem translate (y : Point d) : ∃ t, ∀ᶠ z in 𝓝 y,
    ∀ u : Point d → ℂ, W.lift u z = W.blend u (z+t) := by
  let a := coord d (rep o (project y))
  have ha : project a = project y := torus_rep o (project y)
  let t := a-y
  have ht : y+t = a := add_sub_cancel _ _
  have hx : Continuous (fun z => z+t) := continuous_id.add continuous_const
  refine ⟨t,?_⟩
  by_cases h : project y ∈ project '' tsupport W.mask
  · obtain ⟨w,hw,he⟩ := h
    have hu : torus ((coord d).symm w) = project y := by
      rwa [torus,ContinuousLinearEquiv.apply_symm_apply]
    have hm : (coord d).symm (y+t) ∈ interior (cell o) := by
      rw [ht,show a = coord d (rep o (project y)) from rfl,ContinuousLinearEquiv.symm_apply_apply,
        ← hu,rep_torus (interior_subset (W.inside (W.region _ hw)))]
      exact W.inside (W.region _ hw)
    filter_upwards [((coord d).symm.continuous.comp hx).continuousAt.eventually
      (isOpen_interior.mem_nhds hm)] with z hz u
    have he' : project (z+t) = project z := by
      rw [show z+t = (z-y)+a by unfold t; abel,project_add,ha,← project_add,sub_add_cancel]
    have hf : torus ((coord d).symm (z+t)) = project z := by
      rwa [torus,ContinuousLinearEquiv.apply_symm_apply]
    change (coord d).symm (z+t) ∈ interior (cell o) at hz
    rw [lift,comp_apply,extend,← hf,rep_torus (interior_subset hz),
      ContinuousLinearEquiv.apply_symm_apply]
  have hy : y+t ∉ tsupport W.mask := by
    rw [ht]
    exact fun hs => h ⟨a,hs,ha⟩
  filter_upwards [(project_continuous d).continuousAt.eventually
    ((W.compact.image (project_continuous d)).isClosed.isOpen_compl.mem_nhds h),
    hx.continuousAt.eventually ((isClosed_tsupport W.mask).isOpen_compl.mem_nhds hy)]
    with z hz hz' u
  have hn : coord d (rep o (project z)) ∉ tsupport W.mask :=
    fun hu => hz ⟨_,hu,torus_rep _ _⟩
  change z+t ∉ tsupport W.mask at hz'
  simp [lift,extend,blend,image_eq_zero_of_notMem_tsupport hn,image_eq_zero_of_notMem_tsupport hz']

end Frame
end EuclideanEstimates
end BerryTabor.Toroidal.FourierLocal
