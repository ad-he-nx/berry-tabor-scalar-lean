module

public import BerryTabor.WeylPower
public import BerryTabor.MatchingWaveUnique

@[expose] public section


/-! # Linear coefficient maps extracted from the unique Weyl expansion -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Filter Topology
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype J]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {θ : ℝ → J → E}
    {a b : Modes J E L} {K : ℕ} {p r : ℕ → Modes J E L}
    {Q W : Family (Op J L)}


def ops (θ : ℝ → J → E) (K : ℕ) (L : Submodule ℤ E) :
    Submodule ℝ (Family (Op J L)) where
  carrier := {Q | ∃ p, Represents θ K Q p}
  zero_mem' := ⟨0,.of_error θ Remainder.zero⟩
  add_mem' := by
    rintro Q W ⟨p,hp⟩ ⟨r,hr⟩
    exact ⟨p+r,hp.add hr⟩
  smul_mem' := by
    rintro t Q ⟨p,hp⟩
    exact ⟨t • p,hp.smul t⟩

def sequenceOf (x : ops θ K L) := Classical.choose (show ∃ p, Represents θ K x.val p from x.property)

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem sequence_rep (x : ops θ K L) : Represents θ K x.val (sequenceOf x) :=
  Classical.choose_spec (show ∃ p, Represents θ K x.val p from x.property)

def sequenceMap (θ : ℝ → J → E) (K : ℕ) (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : ops θ K L →ₗ[ℝ] (ℕ → Modes J E L) where
  toFun := sequenceOf
  map_add' x y := (sequence_rep (x+y)).unique ((sequence_rep x).add (sequence_rep y))
  map_smul' t x := (sequence_rep (t • x)).unique ((sequence_rep x).smul t)

def coeff (θ : ℝ → J → E) (K : ℕ) {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] (i : ℕ) :
    Family (Op J L) →ₗ[ℝ] Modes J E L :=
  (LinearMap.proj i).comp (sequenceMap θ K L).exists_extend.choose

theorem Represents.coeff_eq (hp : Represents θ K Q p) : (fun i => coeff θ K i Q) = p := by
  let x : ops θ K L := ⟨Q,p,hp⟩
  have he := LinearMap.congr_fun (sequenceMap θ K L).exists_extend.choose_spec x
  exact he.trans ((sequence_rep x).unique hp)

theorem coeff_rep (h : Q ∈ ops θ K L) :
    Represents θ K Q (fun i => coeff θ K i Q) := by
  obtain ⟨p,hp⟩ := h
  rw [hp.coeff_eq]
  exact hp

end BerryTabor.Toroidal
