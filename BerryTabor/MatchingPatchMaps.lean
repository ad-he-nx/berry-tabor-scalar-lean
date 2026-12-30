module

public import BerryTabor.MatchingPatchError
public import BerryTabor.RareRapidAtlasMaps

@[expose] public section


/-!
# Local operators on disjoint cutoffs and arbitrary compact patches

The same Fourier identification works simultaneously on all components.
An arbitrary h-dependent unitary change of representation is allowed,
and the perturbation may include an error of the prescribed relative order.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes.GrowingLower

open Set Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (lattice coord Space)
open scoped ContDiff

variable {d m : ℕ} {f : Point d → ℝ} (A : GrowingLower f) (θ : Offset d)
    (hf : ContDiff ℝ ∞ f) {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] (U : ℝ → Y ≃ₗᵢ[ℂ] State d) {R : ℝ → Operator d}

def generalPatch {K : Set (Space d)} (hK : IsCompact K)
    (hr : Remainder (order d) (R-A.coupling θ)) (hf : ContDiff ℝ ∞ f) :
    PatchMap (fun h => transport (U h) (A.general θ R h)) K A.terms where
  D := patch d (patch_covers hK).choose
  opened := open_patch _ _
  collar := (patch_covers hK).choose_spec
  θ := θ
  U h := identify (U h).symm
  q := A.cropped (patch_covers hK).choose
  rapid := A.cropped_rapid hf _
  germ _ hx _ hi := A.cropped_germ ((patch_covers hK).choose_spec hx) hi
  estimate a := A.estimate θ hf a U hr

theorem exact_remainder :
    Remainder (order d) (A.coupling θ - A.coupling θ) := by
  rw [sub_self]
  exact Remainder.zero

def physicalPatch {K : Set (Space d)} (hK : IsCompact K) (hf : ContDiff ℝ ∞ f) :
    PatchMap (A.physical θ) K A.terms :=
  A.generalPatch θ (fun _ => torusUnitary d) hK (A.exact_remainder θ) hf

def chartMaps {X : Type*} (O : Unit → Set (Space d)) (tube : Unit → Set (Space d) → Set X)
    (hf : ContDiff ℝ ∞ f) :
    ChartMaps (A.physical θ) O (fun _ => A.terms) tube where
  localMap c := A.physicalPatch θ c.compact hf
  cross _ _ hne := (hne (Subsingleton.elim _ _)).elim

variable {J : Type} [Fintype J] (χ : J → Space d → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (χ i)) (hc : ∀ i, HasCompactSupport (χ i))
    (hd : Pairwise fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j)))

include hf hs hc hd

theorem generalLocalOperators (hr : Remainder (order d) (R-A.coupling θ)) :
    ∃ m : ℕ, (∀ i, tsupport (χ i) ⊆ patch d m) ∧
      LocalOperators d (fun h => transport (U h) (A.general θ R h))
        (fun _ : J => expand θ (order d) (A.cropped m)) (fun i => multiplierCut θ (χ i)) := by
  obtain ⟨m,hm⟩ := patch_covers (isCompact_iUnion (f := fun i => tsupport (χ i)) hc)
  have he (i) : tsupport (χ i) ⊆ patch d m := (subset_iUnion _ i).trans hm
  let a (i) : TestCut (patch d m) := ⟨χ i,hs i,hc i,he i⟩
  refine ⟨m,he,LocalOperators.of_charts (U := fun _ h => identify (U h).symm)
    (fun i => A.estimate θ hf (a i) U hr) ?_⟩
  intro i j hij
  refine ⟨0,le_rfl,.of_forall fun h => ?_⟩
  erw [Overlap,identify_gram,(a i).orthogonal (a j) θ (hd hij),norm_zero,zero_mul]

theorem localOperators :
    ∃ m : ℕ, (∀ i, tsupport (χ i) ⊆ patch d m) ∧
      LocalOperators d (A.physical θ) (fun _ : J => expand θ (order d) (A.cropped m))
        (fun i => multiplierCut θ (χ i)) :=
  A.generalLocalOperators θ hf (fun _ => torusUnitary d) χ hs hc hd (A.exact_remainder θ)

theorem localModels {S : J → Set (Space d)}
    (hn : ∀ i x, x ∈ S i → χ i =ᶠ[𝓝 x] 1) :
    ∃ M : LocalModels d S (fun _ => A.terms), LocalOperators d (A.physical θ) M.Q M.A := by
  obtain ⟨m,hm,hl⟩ := A.localOperators θ hf χ hs hc hd
  have he (i) (x) (hx : x ∈ S i) : x ∈ patch d m :=
    hm i (subset_tsupport _ (show χ i x ≠ 0 from (hn i x hx).eq_of_nhds ▸ one_ne_zero))
  exact ⟨⟨fun h _ => θ h (),χ,fun _ => A.cropped m,hs,hc,hn,fun _ => A.cropped_rapid hf m,
    fun i x hx _ hi => A.cropped_germ (he i x hx) hi⟩,hl⟩

end BerryTabor.Toroidal.RapidModes.GrowingLower
