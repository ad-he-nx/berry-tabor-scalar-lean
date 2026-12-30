module

public import BerryTabor.RareWaveFormal

@[expose] public section


/-!
# Comparing coefficients in two chart systems

Only one corresponding chart label and one action point are fixed. The
first system may use an infinite list of charts, while the other can be a
finite selection with repetitions. Agreement of one germ per mode passes
through the Weyl product independently of the two support choices.
-/

open Filter Set Topology
open scoped ContDiff Classical

noncomputable section

namespace BerryTabor.Toroidal
open Symbol

variable {E J J' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : J} {j' : J'} {x : E}
    {f g : J → E → ℂ} {f' g' : J' → E → ℂ}

lemma directional_germ (hf : f j =ᶠ[𝓝 x] f' j') (v : E) :
    directional f v j =ᶠ[𝓝 x] directional f' v j' := by
  filter_upwards [hf.fderiv (𝕜 := ℝ)] with y hy
  exact congrArg (fun A : E →L[ℝ] ℂ => A v) hy

lemma interaction_germ (hf : f j =ᶠ[𝓝 x] f' j') (hg : g j =ᶠ[𝓝 x] g' j')
    (k l : E) (i : ℕ) :
    interaction i f g k l 0 j =ᶠ[𝓝 x] interaction i f' g' k l 0 j' := by
  induction i generalizing f f' g g' with
  | zero =>
    simp only [interaction,convolution_zero]
    exact hf.mul hg
  | succ i ih =>
    simp only [interaction,Pi.add_apply]
    exact (ih (directional_germ hf ((1/2:ℝ) • l)) hg).add
      (ih hf (directional_germ hg (-((1/2:ℝ) • k))))

lemma term_germ (hf : f j =ᶠ[𝓝 x] f' j') (hg : g j =ᶠ[𝓝 x] g' j')
    (k l : E) (i : ℕ) : term f g k l i j =ᶠ[𝓝 x] term f' g' k l i j' :=
  (interaction_germ hf hg k l i).fun_comp ((i.factorial:ℝ)⁻¹ • ·)

variable {L : Submodule ℤ E} {a b : Modes J E L} {a' b' : Modes J' E L}

def AgreeAt (j : J) (j' : J') (x : E) (a : Modes J E L) (a' : Modes J' E L) : Prop :=
  ∀ k, mode a k j =ᶠ[𝓝 x] mode a' k j'

namespace AgreeAt

section
omit [NormedSpace ℝ E]

theorem eq (ha : AgreeAt j j' x a a') (k : L) : a j x k = a' j' x k := (ha k).eq_of_nhds

theorem zero : AgreeAt j j' x (0 : Modes J E L) (0 : Modes J' E L) :=
  fun _ => EventuallyEq.rfl

theorem add (ha : AgreeAt j j' x a a') (hb : AgreeAt j j' x b b') :
    AgreeAt j j' x (a+b) (a'+b') := fun k => (ha k).add (hb k)

theorem sub (ha : AgreeAt j j' x a a') (hb : AgreeAt j j' x b b') :
    AgreeAt j j' x (a-b) (a'-b') := fun k => (ha k).sub (hb k)

theorem smul (ha : AgreeAt j j' x a a') (c : ℝ) :
    AgreeAt j j' x (c • a) (c • a') := fun k => (ha k).fun_comp (c • ·)

theorem sum {ι : Type*} (s : Finset ι) {p : ι → Modes J E L} {q : ι → Modes J' E L}
    (h : ∀ i ∈ s, AgreeAt j j' x (p i) (q i)) :
    AgreeAt j j' x (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem single (k : L) (hf : f j =ᶠ[𝓝 x] f' j') :
    AgreeAt j j' x (spike k f) (spike k f') := by
  intro l
  rw [mode_spike,mode_spike]
  split
  · exact hf
  · exact EventuallyEq.rfl

end

theorem same_productTerm (ha : AgreeAt j j' x a a') (hb : AgreeAt j j' x b b')
    (s t : Finset L) (i : ℕ) :
    AgreeAt j j' x (productTerm s t a b i) (productTerm s t a' b' i) := by
  unfold productTerm
  exact sum s fun k _ => sum t fun l _ =>
    single _ (term_germ (ha k) (hb l) _ _ _)

theorem productTerm (ha : AgreeAt j j' x a a') (hb : AgreeAt j j' x b b')
    {s t s' t' : Finset L} (hs : Supported a s) (ht : Supported b t)
    (hs' : Supported a' s') (ht' : Supported b' t') (i : ℕ) :
    AgreeAt j j' x (productTerm s t a b i) (productTerm s' t' a' b' i) := by
  rw [productTerm_enlarge hs ht (u := s ∪ s') (v := t ∪ t')
    Finset.subset_union_left Finset.subset_union_left,
    productTerm_enlarge hs' ht' (u := s ∪ s') (v := t ∪ t')
    Finset.subset_union_right Finset.subset_union_right]
  exact ha.same_productTerm hb _ _ _

section Inner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {M : Submodule ℤ V} {u : Modes J V M} {u' : Modes J' V M} {y : V}
    {freq : J → V → V} {freq' : J' → V → V}
    {H : Background J V} {H' : Background J' V}

omit [InnerProductSpace ℝ V] in
lemma principal (M : Submodule ℤ V) (he : H j =ᶠ[𝓝 y] H' j') :
    AgreeAt j j' y (Symbol.principal H M) (Symbol.principal H' M) := by
  intro k
  filter_upwards [he] with z hz
  simp only [mode,Symbol.principal,hz]

lemma multiplier (hu : AgreeAt j j' y u u') (he : freq j =ᶠ[𝓝 y] freq' j') (δ : ℝ) (τ : ℕ) :
    AgreeAt j j' y (Symbol.multiplier freq δ τ u) (Symbol.multiplier freq' δ τ u') := by
  intro k
  filter_upwards [hu k,he] with z hz hξ
  change u j z k = u' j' z k at hz
  simp only [mode,Symbol.multiplier,divisor,hξ,hz]

lemma frequencies [CompleteSpace V] (he : H j =ᶠ[𝓝 y] H' j') :
    Toroidal.frequencies H j =ᶠ[𝓝 y] Toroidal.frequencies H' j' :=
  (he.fderiv (𝕜 := ℝ)).fun_comp (InnerProductSpace.toDual ℝ V).symm

end Inner
end AgreeAt

end BerryTabor.Toroidal
