module

public import BerryTabor.RareRapidPatch

@[expose] public section


/-!
# Comparison on arbitrary finite families from chartwise estimates

A single intertwiner is used for all selected cells in the same original
chart. Only charts with distinct indices require an additional estimate,
only on cutoffs with disjoint physical images, and only in pairs.
-/

open Filter Set Topology
open scoped ContDiff Classical

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Symbol IntegralActions

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {ι X : Type*} {d : ℕ} {P : ℝ → Y →ₗ.[ℂ] Y} {O : ι → Set (Space d)}
    {g : ι → Coefficients d} {tube : ι → Set (Space d) → Set X}

structure Patch (O : ι → Set (Space d)) where
  chart : ι
  K : Set (Space d)
  compact : IsCompact K
  inside : K ⊆ O chart

structure ChartMaps (P : ℝ → Y →ₗ.[ℂ] Y) (O : ι → Set (Space d))
    (g : ι → Coefficients d) (tube : ι → Set (Space d) → Set X) where
  localMap : ∀ c : Patch O, PatchMap P c.K (g c.chart)
  cross : ∀ c e : Patch O, c.chart ≠ e.chart →
    ∀ (a : TestCut (localMap c).D) (b : TestCut (localMap e).D),
      Disjoint (tube c.chart (tsupport a.χ)) (tube e.chart (tsupport b.χ)) →
      Remainder (d+1) (Overlap (localMap c).U (localMap e).U
        (a.A (localMap c).θ) (b.A (localMap e).θ))

namespace ChartMaps

variable (T : ChartMaps P O g tube)

private theorem separate (C : ι → Patch O) (hc : ∀ i, (C i).chart = i) {i j : ι}
    (a : TestCut (T.localMap (C i)).D) (b : TestCut (T.localMap (C j)).D)
    (hs : i = j → Disjoint (tsupport a.χ) (tsupport b.χ))
    (ht : i ≠ j → Disjoint (tube i (tsupport a.χ)) (tube j (tsupport b.χ))) :
    Remainder (d+1) (Overlap (T.localMap (C i)).U (T.localMap (C j)).U
      (a.A (T.localMap (C i)).θ) (b.A (T.localMap (C j)).θ)) := by
  by_cases h : i = j
  · subst j
    exact (T.localMap (C i)).separate a b (hs rfl)
  · exact T.cross _ _ (by rwa [hc,hc]) a b (by simpa only [hc] using ht h)

variable {J : Type} [Fintype J] {κ : J → ι} {S W : J → Set (Space d)}

private def group (κ : J → ι) (S : J → Set (Space d)) (hS : ∀ i, IsCompact (S i))
    (ho : ∀ i, S i ⊆ O (κ i)) (j : ι) : Patch O where
  chart := j
  K := ⋃ i, ⋃ _ : κ i = j, S i
  compact := isCompact_iUnion fun i => isCompact_iUnion fun _ => hS i
  inside := iUnion_subset fun i => iUnion_subset fun h => h ▸ ho i

include T in
theorem assemble {r : J → Coefficients d}
    (hS : ∀ i, IsCompact (S i)) (hw : ∀ i, IsOpen (W i))
    (hs : ∀ i, S i ⊆ W i) (ho : ∀ i, W i ⊆ O (κ i))
    (hd : ∀ i j, i ≠ j → κ i = κ j → Disjoint (W i) (W j))
    (ht : ∀ i j, i ≠ j → κ i ≠ κ j → ∀ A ⊆ W i, ∀ B ⊆ W j,
      Disjoint (tube (κ i) A) (tube (κ j) B))
    (hg : ∀ i x, x ∈ S i → ∀ k < order d, AgreeAt () () x (g (κ i) k) (r i k)) :
    ∃ M : LocalModels d S r, LocalOperators d P M.Q M.A := by
  let C := group κ S hS (fun i => (hs i).trans (ho i))
  have hi (i : J) : S i ⊆ (C (κ i)).K := fun x hx =>
    mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨rfl,hx⟩⟩
  let D (i : J) := T.localMap (C (κ i))
  have he (i : J) : ∃ a : TestCut (D i).D,
      tsupport a.χ ⊆ W i ∧ ∀ x ∈ S i, a.χ =ᶠ[𝓝 x] 1 := by
    obtain ⟨χ,hχ,hc,hin,hn⟩ := smooth_smaller (hS i) (U := W i ∩ (D i).D)
      (fun x hx => ((hw i).inter (D i).opened).mem_nhds ⟨hs i hx,(D i).collar (hi i hx)⟩)
    exact ⟨⟨χ,hχ,hc,hin.trans inter_subset_right⟩,hin.trans inter_subset_left,hn⟩
  choose a ha hn using he
  let M : LocalModels d S r :=
    { θ := fun h i => (D i).θ h ()
      χ := fun i => (a i).χ
      q := fun i => (D i).q
      smooth := fun i => (a i).smooth
      compact := fun i => (a i).compact
      near := hn
      rapid := fun i => (D i).rapid
      germ := fun i x hx k hk => EventuallyEq.trans ((D i).germ x (hi i hx) k hk) (hg i x hx k hk) }
  refine ⟨M,LocalOperators.of_charts (U := fun i => (D i).U)
    (fun i => (D i).estimate (a i)) ?_⟩
  intro i j hij
  exact T.separate C (fun _ => rfl) (i := κ i) (j := κ j) (a i) (a j)
    (fun h => (hd i j hij h).mono (ha i) (ha j))
    (fun h => ht i j hij h _ (ha i) _ (ha j))

end ChartMaps
end BerryTabor.Toroidal.RapidModes
