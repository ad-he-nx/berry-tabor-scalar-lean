module

public import BerryTabor.DivisionGenerated

@[expose] public section


/-!
# Principal symbols as exact quotient classes

Here a principal symbol means the equivalence class modulo h times
another packet. Its index in the countable generated class is stored
in the zero coordinate of the reference Hilbert space.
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
theorem index_exists (d : ℕ) (hc : (Q : Set (ℝ → Y)).Countable) :
    ∃ f : Q → State d, Function.Injective f := by
  let : Countable Q := hc.to_subtype
  obtain ⟨i,hi⟩ := Countable.exists_injective_nat Q
  refine ⟨fun u => (i u : ℂ) • e () (0:lattice d),?_⟩
  intro u v he
  apply hi
  simpa [norm_smul] using congrArg norm he

namespace Modulo

def coset (Q : AddSubgroup (ℝ → Y)) (T : ℝ → Y) : Set Q := {u | Modulo Q T u.val}

open scoped Classical in
def index (f : Q → State d) (s : Set Q) := if h : s.Nonempty then f h.some else 0

theorem coset_eq (h : Modulo Q T U) : coset Q T = coset Q U := by
  ext u
  exact ⟨fun hm => h.symm.trans hm,fun hm => h.trans hm⟩

theorem of_index_eq {f : Q → State d} (hf : Function.Injective f) (ht : T ∈ Q) (hu : U ∈ Q)
    (he : index f (coset Q T) = index f (coset Q U)) : Modulo Q T U := by
  have ht' : (coset Q T).Nonempty := ⟨⟨T,ht⟩,.refl _ _⟩
  have hu' : (coset Q U).Nonempty := ⟨⟨U,hu⟩,.refl _ _⟩
  simp only [index,ht',hu',↓reduceDIte] at he
  have hu'' : ht'.some ∈ coset Q U := (hf he).symm ▸ hu'.some_mem
  exact Modulo.trans ht'.some_mem (Modulo.symm hu'')

end Modulo

theorem principal (ht : T ∈ Q) (hb : ∀ U ∈ Q, Bounded U)
    (hL : ∀ U ∈ Q, Leading Q cut θ A U) :
    ∃ P : Polar.PrincipalPackets D θ A, T ∈ P.packets := by
  obtain ⟨R,hr,hT,hc,hl⟩ := countable_class ht hL
  obtain ⟨f,hf⟩ := index_exists d hc
  refine ⟨⟨R,fun U => Modulo.index f (Modulo.coset R U),fun U hu => hb U (hr hu),
    fun _ hu _ hv he => Modulo.of_index_eq hf hu hv he,?_⟩,hT⟩
  intro U hu
  obtain ⟨v,⟨C,hC,hv⟩,hcut,hq,hm⟩ := hl U hu
  exact ⟨cut,v,⟨C,hC,hv.and hcut⟩,hq,congrArg (Modulo.index f) hm.coset_eq⟩

end BerryTabor.Canonical.Division
