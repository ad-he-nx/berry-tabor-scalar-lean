module

public import BerryTabor.DivisionProbe

@[expose] public section


/-!
# Congruence of sampled packet families modulo h

Every correction stays in the same class. The lifting property is
stable under all finite sums with a single frequency cutoff.
-/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology MeasureTheory IntegralActions Symbol Toroidal Stationary
open RapidModes (TestCut)
open scoped ContDiff

variable {d n : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {D : Set (Space d)} {x : Space d} {θ : Offset d}
    {k : ℝ → lattice d} {A : Polar.Map (State d) Y}
    {Q : AddSubgroup (ℝ → Y)} {cut : TestCut D} {T U V : ℝ → Y}

omit [InnerProductSpace ℂ Y] in
section
def Bounded (T : ℝ → Y) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖T h‖ ≤ C

theorem Bounded.zero : Bounded (0 : ℝ → Y) := ⟨0,le_rfl,by simp⟩

theorem Bounded.neg (ht : Bounded T) : Bounded (-T) := by
  obtain ⟨C,hC,h⟩ := ht
  exact ⟨C,hC,by simpa using h⟩

theorem Bounded.add (ht : Bounded T) (hu : Bounded U) : Bounded (T + U) := by
  obtain ⟨C,hC,h⟩ := ht
  obtain ⟨B,hB,k⟩ := hu
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  filter_upwards [h,k] with r hr hs
  exact (norm_add_le _ _).trans (add_le_add hr hs)

theorem Bounded.congr (ht : Bounded T) (he : T =ᶠ[𝓝[>] 0] U) : Bounded U := by
  obtain ⟨C,hC,h⟩ := ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h,he] with r hr hs
  rwa [← hs]

end
def Modulo (Q : AddSubgroup (ℝ → Y)) (T U : ℝ → Y) : Prop :=
  ∃ R ∈ Q, ∀ᶠ h : ℝ in 𝓝[>] 0, T h - U h = h • R h

namespace Modulo

theorem of_eventuallyEq (he : T =ᶠ[𝓝[>] 0] U) : Modulo Q T U := by
  refine ⟨0,Q.zero_mem,?_⟩
  filter_upwards [he] with h hh
  simp [hh]

theorem refl (Q : AddSubgroup (ℝ → Y)) (T : ℝ → Y) : Modulo Q T T :=
  of_eventuallyEq .rfl

theorem symm (he : Modulo Q T U) : Modulo Q U T := by
  obtain ⟨R,hR,hr⟩ := he
  refine ⟨-R,Q.neg_mem hR,?_⟩
  filter_upwards [hr] with h hh
  rw [Pi.neg_apply,smul_neg,← hh,neg_sub]

theorem trans (he : Modulo Q T U) (hf : Modulo Q U V) : Modulo Q T V := by
  obtain ⟨R,hR,hr⟩ := he
  obtain ⟨S,hS,hs⟩ := hf
  refine ⟨R+S,Q.add_mem hR hS,?_⟩
  filter_upwards [hr,hs] with h hh hf
  rw [Pi.add_apply,smul_add,← hh,← hf,sub_add_sub_cancel]

theorem neg (he : Modulo Q T U) : Modulo Q (-T) (-U) := by
  obtain ⟨R,hR,hr⟩ := he
  refine ⟨-R,Q.neg_mem hR,?_⟩
  filter_upwards [hr] with h hh
  rw [Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,smul_neg,← hh]
  abel

theorem add {W : ℝ → Y} (he : Modulo Q T U) (hf : Modulo Q V W) :
    Modulo Q (T+V) (U+W) := by
  obtain ⟨R,hR,hr⟩ := he
  obtain ⟨S,hS,hs⟩ := hf
  refine ⟨R+S,Q.add_mem hR hS,?_⟩
  filter_upwards [hr,hs] with h hh hf
  simp only [Pi.add_apply,smul_add,← hh,← hf]
  abel

theorem sum {F G : Fin n → ℝ → Y} (he : ∀ i, Modulo Q (F i) (G i)) :
    Modulo Q (∑ i, F i) (∑ i, G i) := by
  suffices ∀ s : Finset (Fin n), Modulo Q (∑ i ∈ s, F i) (∑ i ∈ s, G i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact refl _ _
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (he i).add ih

end Modulo

def realize (A : Polar.Map (State d) Y) (v : ℝ → State d) : ℝ → Y := fun h => A h (v h)

def Leading (Q : AddSubgroup (ℝ → Y)) (cut : TestCut D) (θ : Offset d)
    (A : Polar.Map (State d) Y) (T : ℝ → Y) : Prop :=
  ∃ v : ℝ → State d, Bounded v ∧ (∀ᶠ h in 𝓝[>] 0, cut.A θ h (v h) = v h) ∧
    realize A v ∈ Q ∧ Modulo Q T (realize A v)

namespace Leading

theorem zero : Leading Q cut θ A 0 := by
  refine ⟨0,.zero,by simp,?_,?_⟩
  · rw [show realize A 0 = 0 by ext; simp [realize]]; exact Q.zero_mem
  · rw [show realize A 0 = 0 by ext; simp [realize]]; exact Modulo.refl Q 0

theorem neg (ht : Leading Q cut θ A T) : Leading Q cut θ A (-T) := by
  obtain ⟨v,hv,he,hq,hm⟩ := ht
  have hh : realize A (-v) = -realize A v := by ext; simp [realize]
  refine ⟨-v,hv.neg,?_,hh.symm ▸ Q.neg_mem hq,hh.symm ▸ hm.neg⟩
  filter_upwards [he] with h hh
  simp [hh]

theorem add (ht : Leading Q cut θ A T) (hu : Leading Q cut θ A U) :
    Leading Q cut θ A (T+U) := by
  obtain ⟨v,hv,he,hq,hm⟩ := ht
  obtain ⟨w,hw,hf,hp,hn⟩ := hu
  have hh : realize A (v+w) = realize A v + realize A w := by ext; simp [realize]
  refine ⟨v+w,hv.add hw,?_,hh.symm ▸ Q.add_mem hq hp,hh.symm ▸ hm.add hn⟩
  filter_upwards [he,hf] with h h1 h2
  simp [h1,h2]

theorem congr (ht : Leading Q cut θ A T) (he : Modulo Q U T) :
    Leading Q cut θ A U := by
  obtain ⟨v,hv,hf,hq,hm⟩ := ht
  exact ⟨v,hv,hf,hq,he.trans hm⟩

end Leading
end BerryTabor.Canonical.Division
