module

public import Mathlib.Algebra.Module.Projective
public import BerryTabor.RareRapidOpenSymbols

@[expose] public section


/-!
# A smooth section of the realizable Hamiltonian jets

There is no need to identify the symmetric tensors inside the full jet
space. Split the range of evaluation at zero linearly, extend the section
to the whole finite dimensional space, and translate to the action point.
-/
noncomputable section
namespace BerryTabor.Toroidal.Angular.JetSection
open Filter MeasureTheory Set Topology IntegralActions Symbol
open scoped ContDiff

variable {d k : ℕ}

def functions (d : ℕ) : Submodule ℝ (Space d → ℝ) where
  carrier := {H | ContDiff ℝ ∞ H}
  add_mem' := by
    intro H G hH hG
    exact (show ContDiff ℝ ∞ H from hH).add (show ContDiff ℝ ∞ G from hG)
  zero_mem' := show ContDiff ℝ ∞ (fun _ : Space d => (0:ℝ)) from contDiff_const
  smul_mem' := by
    intro c H h
    exact ContDiff.const_smul c (show ContDiff ℝ ∞ H from h)

def evaluate (d k : ℕ) : functions d →ₗ[ℝ] Derivatives d k where
  toFun H i := iteratedFDeriv ℝ i.val H.val 0
  map_add' H G := by
    funext i
    change iteratedFDeriv ℝ i.val (H.val + G.val) 0 = _
    have h : ContDiff ℝ ∞ H.val := H.property
    have g : ContDiff ℝ ∞ G.val := G.property
    rw [iteratedFDeriv_add (h.of_le (by simp)) (g.of_le (by simp))]
    rfl
  map_smul' c H := by
    funext i
    have h : ContDiff ℝ ∞ H.val := H.property
    exact iteratedFDeriv_const_smul_apply ((h.of_le (by simp)).contDiffAt)

theorem split (d k : ℕ) :
    ∃ B : Derivatives d k →ₗ[ℝ] functions d, ∀ H, evaluate d k (B (evaluate d k H)) = evaluate d k H := by
  let L := evaluate d k
  let : Module.Projective ℝ L.range := Module.Projective.of_basis (Module.Basis.ofVectorSpace ℝ L.range)
  obtain ⟨r,hr⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨B,hB⟩ := r.exists_extend
  refine ⟨B,fun H => ?_⟩
  let z := L.rangeRestrict H
  have he : B (L H) = r z := LinearMap.congr_fun hB z
  change L (B (L H)) = L H
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hr z)

def sectionMap (d k : ℕ) := (split d k).choose

def realize (v : Input d k) (x : Space d) :=
  (sectionMap d k v.2).val (x - v.1)

theorem section_smooth : ContDiff ℝ ∞ (fun z : Input d k × Space d => realize z.1 z.2) := by
  let : FiniteDimensional ℝ (Input d k) := finite_input d k
  let : FiniteDimensional ℝ (Derivatives d k) := FiniteDimensional.of_injective
    (LinearMap.inr ℝ (Space d) (Derivatives d k)) (LinearMap.inr_injective)
  let b := Module.finBasis ℝ (Derivatives d k)
  let L := sectionMap d k
  let f (z : Input d k × Space d) := z.2 - z.1.1
  let g (i) (z : Input d k × Space d) := (b.coord i z.1.2) * (L (b i)).val (f z)
  have he : (fun z : Input d k × Space d => realize z.1 z.2) =
      fun z => ∑ i, g i z := by
    funext z
    let V : functions d →ₗ[ℝ] ℝ := (LinearMap.proj (f z)).comp (functions d).subtype
    have hh := congrArg (V.comp L) (b.sum_repr z.1.2)
    rw [map_sum] at hh
    simp only [map_smul] at hh
    exact hh.symm
  rw [he]
  apply ContDiff.sum
  intro i _
  have hs : ContDiff ℝ ∞ (L (b i)).val := (L (b i)).property
  exact ((b.coord i).toContinuousLinearMap.contDiff.comp contDiff_fst.snd).mul
    (hs.comp (contDiff_snd.sub contDiff_fst.fst))

theorem jet_realize {H : Space d → ℝ} (h : ContDiff ℝ ∞ H) (x : Space d) :
    jet k (fun _ => realize (jet k (fun _ => H) () x)) () x = jet k (fun _ => H) () x := by
  let F : functions d := ⟨fun y => H (x+y),h.comp (contDiff_const.add contDiff_id)⟩
  have he : (jet k (fun _ => H) () x).2 = evaluate d k F := by
    funext i
    change _ = iteratedFDeriv ℝ i.val (fun y => H (x+y)) 0
    rw [iteratedFDeriv_comp_add_left,add_zero]
    rfl
  refine Prod.ext rfl ?_
  funext i
  let v := jet k (fun _ => H) () x
  change iteratedFDeriv ℝ i.val (fun y => (sectionMap d k v.2).val (y - x)) x = v.2 i
  simp only [sub_eq_add_neg,iteratedFDeriv_comp_add_right,add_neg_cancel]
  change evaluate d k (sectionMap d k v.2) i = v.2 i
  unfold v
  rw [he]
  exact congrFun ((split d k).choose_spec F) i

end BerryTabor.Toroidal.Angular.JetSection
