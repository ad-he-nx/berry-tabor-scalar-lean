module

public import BerryTabor.RarePolarCharts

@[expose] public section


/-!
# Normalized scalar rules from the original angular coefficients

The Gram symbol has leading coefficient one. Its lower coefficients
and the lower coefficients of the energy compression may independently
depend on the input Hamiltonian. Nothing about the regularity of the
normalized symbol is assumed.
-/

open Filter Set Topology

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal.RapidModes
open Toroidal (Background)

variable {d : ℕ}

def gramSeries (p : Series d) : Series d := fun i => if i = 0 then oneMode d else p i

theorem unit_rule (d : ℕ) :
    ModeRule (fun _ : Background Unit (Space d) => oneMode d) := by
  have hh := ModeRule.principal (J := Unit) (lattice d)
  refine ⟨fun k => ⟨fun _ => rfl,?_⟩,?_⟩
  · intro Z Y _ _ _ H hH
    exact (hh.localModes k).family (H := fun (_:Z) (_:Y) => 1)
      (fun _ => Cube.Family.constant contDiff_const)
  · intro Z Y _ _ _ H hH
    exact hh.joint (H := fun (_:Z) (_:Y) => 1)
      (fun _ => Cube.Family.constant contDiff_const)

def gramRecipe (p : Recipe d) : Recipe d where
  val H := gramSeries ((p.physical (order d)).val H)
  rule := by
    intro i
    by_cases h : i = 0
    · simp only [gramSeries,ite_eq_left h]; exact unit_rule d
    · simp only [gramSeries,ite_eq_right h]; exact (p.physical (order d)).rule i

def recipe (p q : Recipe d) : Recipe d :=
  prescription (gramRecipe p) (q.physical (order d)) (order d)

theorem agree_physical {x : Space d} {f : Series d} {p : Recipe d}
    {H : Background Unit (Space d)}
    (he : ∀ i < order d, AgreeAt () () x (f i) ((p.physical (order d)).val H i)) :
    SeqAgreeAt () () x (truncate (order d) f) ((p.physical (order d)).val H) := by
  intro i
  rw [truncate]
  split
  · exact he _ (by assumption)
  rw [p.physical_trunc H (by unfold order; omega) (by omega)]
  exact EventuallyEq.rfl

theorem agree_gram {x : Space d} {f : Series d} {p : Recipe d}
    {H : Background Unit (Space d)}
    (he : ∀ i < order d, AgreeAt () () x (f i) ((p.physical (order d)).val H i)) :
    SeqAgreeAt () () x (truncate (order d) (gramSeries f)) ((gramRecipe p).val H) := by
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [truncate,show 0 < order d by unfold order; omega,ite_true,gramSeries,gramRecipe]
    exact EventuallyEq.rfl
  simp only [gramRecipe,gramSeries,ite_eq_right hi,truncate]
  exact agree_physical he i

theorem recipe_principal (p q : Recipe d) (H : Background Unit (Space d)) :
    (recipe p q).val H 0 = (q.physical (order d)).val H 0 := by
  funext j x
  cases j
  exact compress_principal (by unfold order; omega)
    (p := (gramRecipe p).val H) (by simp [gramRecipe,gramSeries]) _

theorem recipe_agree {x : Space d} {f g : Series d} {p q : Recipe d}
    {H : Background Unit (Space d)}
    (hp : ∀ i < order d, AgreeAt () () x (f i) ((p.physical (order d)).val H i))
    (hq : ∀ i < order d, AgreeAt () () x (g i) ((q.physical (order d)).val H i))
    (i : ℕ) (hi : i < order d) :
    AgreeAt () () x (symbol (gramSeries f) g i)
      (((recipe p q).physical (order d)).val H i) := by
  have he : AgreeAt () () x (symbol (gramSeries f) g i) (hermitian ((recipe p q).val H i)) :=
    agree_hermitian (compress_agree (agree_gram hp) (agree_physical hq) (order d) i)
  by_cases h : i = 0
  · subst i
    rw [recipe_principal,hermitian_eq (q.physical_adj _ H _),Formal.physical_first] at he
    rw [Formal.physical_first]
    exact he
  simp only [Formal.physical,ite_eq_right h,ite_eq_left hi]
  exact he

end BerryTabor.Polar
