module

public import BerryTabor.Panel
public import BerryTabor.ConcentrationGeneral
public import BerryTabor.ConcentrationJetCountable

@[expose] public section


/-!
# Disjoint charts and extensions of a finite set of normalized boxes

Each chart accepts compactly supported smooth perturbations. An individual
perturbation has zero effect in the other disjoint charts. Within a chart
we choose a compact buffer around each closed box, avoiding the other
boxes in that chart. Summing the localized perturbations produces the
simultaneous extension required by a panel.
-/

noncomputable section

namespace BerryTabor

open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)
open Batch (Frame FunctionSpace)

variable {H E : Type} [MeasurableSpace H] [TopologicalSpace E] [AddCommGroup E]

structure ActionAtlas (shift : H → E → H) (d : ℕ) where
  O : ℕ → Set (Point d)
  opened : ∀ j, IsOpen (O j)
  read : ℕ → H → FunctionSpace d
  obs : ∀ j, Measurable (read j)
  add : ∀ u v w, shift u (v + w) = shift (shift u v) w
  lift : ∀ j (K : Set (Point d)), IsCompact K → K ⊆ O j → Cube.supported K → E
  cont : ∀ j K hK hk, Continuous (lift j K hK hk)
  zero : ∀ j K hK hk, lift j K hK hk 0 = 0
  same : ∀ j K hK hk (v : Cube.supported K) u x, x ∈ O j →
    (read j (shift u (lift j K hK hk v))).val x = (read j u).val x + v.val.val x
  other : ∀ j K hK hk (v : Cube.supported K) u i, i ≠ j → ∀ x ∈ O i,
    (read i (shift u (lift j K hK hk v))).val x = (read i u).val x

namespace ActionAtlas

variable {shift : H → E → H} {d m : ℕ}
    (A : ActionAtlas shift d) (j : Fin m → ℕ) (F : Fin m → Frame d) {L : ℝ}


structure LocalLift (t : ℕ) (K V : Set (Point d)) where
  map : FunctionSpace d → E
  cont : Continuous map
  zero : map 0 = 0
  germ : ∀ v u x, x ∈ K → (A.read t (shift u (map v))).val =ᶠ[𝓝 x]
    fun y => (A.read t u).val y + v.val y
  outside : ∀ v u x, x ∈ A.O t → x ∉ V →
    (A.read t (shift u (map v))).val x = (A.read t u).val x
  other : ∀ v u i, i ≠ t → ∀ x ∈ A.O i,
    (A.read i (shift u (map v))).val x = (A.read i u).val x

def localized (t : ℕ) {K V : Set (Point d)}
    (hV : IsOpen V) (hO : V ⊆ A.O t) (hK : IsCompact K) (hk : K ⊆ V) :
    A.LocalLift t K V := by
  apply Classical.choice
  obtain ⟨L,hL,hkl,hlv⟩ := exists_compact_between hK hV hk
  obtain ⟨W,hW,hw,hw'⟩ := normal_exists_closure_subset hK.isClosed isOpen_interior hkl
  obtain ⟨f,hf,_,h₀,h₁⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    isOpen_interior.isClosed_compl isClosed_closure (Set.disjoint_left.mpr fun _ hx hy =>
      hx (hw' hy))
  let g : FunctionSpace d := ⟨f,hf⟩
  have hs (v : FunctionSpace d) : Cube.mul g v ∈ Cube.supported L := by
    intro x hx
    change f x * v.val x = 0
    rw [(h₀ x).mp (fun h => hx (interior_subset h)),zero_mul]
  let α : FunctionSpace d → Cube.supported L := fun v => ⟨Cube.mul g v,hs v⟩
  have hc : Continuous α := (Cube.mul_continuous g).subtype_mk hs
  have hz : α 0 = 0 := Subtype.ext (Cube.variation_eq (funext fun x => mul_zero _))
  have hl := hlv.trans hO
  refine ⟨A.lift t L hL hl ∘ α,(A.cont _ _ _ _).comp hc,?_,?_,?_,?_⟩
  · rw [Function.comp_apply,hz,A.zero]
  · intro v u x hx
    filter_upwards [hW.mem_nhds (hw hx)] with y hy
    rw [Function.comp_apply,A.same _ _ _ _ _ _ _ (hl (interior_subset (hw' (subset_closure hy))))]
    change _ + f y * v.val y = _
    rw [(h₁ y).mp (subset_closure hy),one_mul]
  · intro v u x hx hx'
    rw [Function.comp_apply,A.same _ _ _ _ _ _ _ hx,(hs v x (fun h => hx' (hlv h))),add_zero]
  · exact fun v u i hi x hx => A.other _ _ _ _ _ _ _ hi _ hx

structure Insertion (L : ℝ) (i : Fin m) where
  map : FunctionSpace d → E
  cont : Continuous map
  zero : map 0 = 0
  effect : ∀ v u k x, x ∈ core 0 1 →
    (A.read (j k) (shift u (map v))).val ((F k).chart L x) =
      (A.read (j k) u).val ((F k).chart L x) + if i = k then v.val x else 0

def insertion (hL : 0 < L)
    (hin : ∀ i, core (F i).lo L ⊆ A.O (j i))
    (hd : ∀ i k, i ≠ k → j i = j k → Disjoint (core (F i).lo L) (core (F k).lo L))
    (i : Fin m) : A.Insertion j F L i := by
  let S := ⋃ k ∈ {k | i ≠ k ∧ j i = j k}, core (F k).lo L
  have hc : IsClosed S := (Set.toFinite _).isClosed_biUnion (fun _ _ => isClosed_Icc)
  have hsub : core (F i).lo L ⊆ A.O (j i) \ S := by
    refine fun x hx => ⟨hin i hx,fun hs => ?_⟩
    obtain ⟨k,⟨hik,hj⟩,hk⟩ := mem_iUnion₂.mp hs
    exact Set.disjoint_left.mp (hd i k hik hj) hx hk
  let B := A.localized (j i) ((A.opened _).sdiff hc) sdiff_subset isCompact_Icc hsub

  refine ⟨B.map ∘ (F i).push L,B.cont.comp ((F i).push_continuous L),?_,?_⟩
  · exact B.zero
  intro v u k x hx
  have hp := (F k).chart_inside hL hx
  have ho := hin k hp
  rw [Function.comp_apply]
  by_cases hik : i = k
  · subst k
    rw [ite_eq_left rfl,(B.germ _ _ _ hp).eq_of_nhds]
    change _ + v.val ((F i).locate L ((F i).chart L x)) = _
    rw [(F i).locate_chart hL]
  rw [ite_eq_right hik,add_zero]
  by_cases ht : j i = j k
  · rw [← ht]
    exact B.outside _ _ _ (ht.symm ▸ ho) fun h =>
      h.2 (mem_iUnion₂.mpr ⟨k,⟨hik,ht⟩,hp⟩)
  · exact B.other _ _ _ (Ne.symm ht) _ ho

private theorem read_zero (u : H) (t : ℕ) {x : Point d} (hx : x ∈ A.O t) :
    (A.read t (shift u 0)).val x = (A.read t u).val x := by
  have he := A.same t ∅ isCompact_empty (empty_subset _) 0 u x hx
  rw [A.zero] at he
  exact he.trans (add_zero _)

theorem insert_all (hL : 0 < L)
    (hin : ∀ i, core (F i).lo L ⊆ A.O (j i))
    (B : ∀ i, A.Insertion j F L i) (k : Fin m) (u : H)
    (v : Fin m → FunctionSpace d) (x : Point d) (hx : x ∈ core 0 1) :
    (A.read (j k) (shift u (∑ i, (B i).map (v i)))).val ((F k).chart L x) =
      (A.read (j k) u).val ((F k).chart L x) + (v k).val x := by
  let p := (F k).chart L x
  have he (s : Finset (Fin m)) :
      (A.read (j k) (shift u (∑ i ∈ s, (B i).map (v i)))).val p =
        (A.read (j k) u).val p + ∑ i ∈ s, if i = k then (v i).val x else 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty,add_zero]
      exact A.read_zero u _ (hin k ((F k).chart_inside hL hx))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm ((B i).map (v i)),
        A.add,(B i).effect _ _ k x hx,ih,add_comm (if i = k then (v i).val x else 0),
        add_assoc]
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] using he Finset.univ

/-- Simultaneous restriction to normalized frames, including several disjoint
frames inside the same chart. -/
def panel [IsTopologicalAddGroup E] (hL : 0 < L)
    (hin : ∀ i, core (F i).lo L ⊆ A.O (j i))
    (hd : ∀ i k, i ≠ k → j i = j k → Disjoint (core (F i).lo L) (core (F k).lo L)) :
    Panel shift d where
  m := m
  read i u := (F i).pull L (A.read (j i) u)
  obs i := ((F i).pull_continuous L).measurable.comp (A.obs (j i))
  extend v := ∑ i, (A.insertion j F hL hin hd i).map (v i)
  cont := continuous_finsetSum _ fun i _ =>
    (A.insertion j F hL hin hd i).cont.comp (continuous_apply i)
  zero := Finset.sum_eq_zero fun i _ => (A.insertion j F hL hin hd i).zero
  identity := A.insert_all j F hL hin (A.insertion j F hL hin hd)

end ActionAtlas
end BerryTabor

