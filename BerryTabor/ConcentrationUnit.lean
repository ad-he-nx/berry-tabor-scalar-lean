module

public import BerryTabor.ConcentrationCutoff
public import BerryTabor.RareFullCube
public import BerryTabor.ShiftLaw

@[expose] public section


/-!
# Shifted grids in the unit cube

The finite menu of labels is independent of the shift. All points of the
actual shifted lattice in the closed unit cube occur, including points
lying on a face. Each exposed coordinate corresponds to one cube of the
single chart numbered zero.
-/

open Filter MeasureTheory Topology

noncomputable section

namespace BerryTabor.Rare.Box.UnitGrid

abbrev Q (d : ℕ) (h : ℝ) := ↥(Probe.selected d {0} (dyadicScale h))
abbrev I (d : ℕ) (h : ℝ) := ↥(Fintype.piFinset
  (fun _ : Fin d => Grid.intBall 0 (1/h + 1)))

variable {d : ℕ} {h : ℝ}

def point (h : ℝ) (u : Shift d) (i : I d h) : Point d :=
  Box.site (fun k => (u k : ℝ)) h i.val

def lo (q : Q d h) : Point d := fun k =>
  q.val.2.left k + 1 / (dyadicScale h : ℝ)^3

def side (h : ℝ) := Scale.width 1 h - 2 / (dyadicScale h : ℝ)^3

open scoped Classical in
def active (h : ℝ) (u : Shift d) (q : Q d h) : Finset (I d h) :=
  Finset.univ.filter (fun i => point h u i ∈ core (lo q) (side h))

open scoped Classical in
def all (h : ℝ) (u : Shift d) : Finset (I d h) :=
  Finset.univ.filter (fun i => point h u i ∈ core 0 1)

def spectrum (H : Point d → ℝ) (h : ℝ) (u : Shift d) : Spectrum :=
  ⟨↥(all h u),inferInstance,fun i => H (point h u i.val)⟩

@[simp] lemma mem_all {u : Shift d} {i : I d h} :
    i ∈ all h u ↔ point h u i ∈ core 0 1 := by
  classical
  simp [all]

@[simp] lemma mem_active {u : Shift d} {q : Q d h} {i : I d h} :
    i ∈ active h u q ↔ point h u i ∈ core (lo q) (side h) := by
  classical
  simp [active]

lemma chart (q : Q d h) : q.val.1 = 0 :=
  Finset.mem_singleton.mp (Probe.mem_selected.mp q.property).1

lemma scale (q : Q d h) : q.val.2.1 = dyadicScale h :=
  (Probe.mem_selected.mp q.property).2

lemma count (d : ℕ) (hj : 0 < dyadicScale h) :
    Fintype.card (Q d h) = (dyadicScale h)^(2*d) := by
  rw [Fintype.card_coe,Probe.selected_count _ _ hj,Finset.card_singleton,one_mul]

lemma menu (hh : 0 < h) {u : Shift d} {z : Label d}
    (hz : site (fun k => (u k : ℝ)) h z ∈ core 0 1) :
    z ∈ Fintype.piFinset (fun _ : Fin d => Grid.intBall 0 (1/h + 1)) := by
  refine Fintype.mem_piFinset.mpr fun k => Grid.mem_intBall ?_
  have h₀ : 0 ≤ h * ((z k : ℝ) + u k) := hz.1 k
  have h₁ : h * ((z k : ℝ) + u k) ≤ 1 := by
    simpa only [site, shift, Pi.zero_apply, zero_add] using hz.2 k
  have hu := (u k).property
  have hv := (le_div_iff₀ hh).mpr ((mul_comm _ _).trans_le h₁)
  have hl := nonneg_of_mul_nonneg_right h₀ hh
  have hp : 0 ≤ 1/h := by positivity
  rw [Int.cast_zero,sub_zero,abs_le]
  constructor <;> linarith [hu.1,hu.2]

def all_patch (hh : 0 < h) (u : Shift d) : Patch (I d h) (all h u) d h 1 where
  x := 0
  θ := fun k => (u k : ℝ)
  label := Subtype.val
  inj := Subtype.val_injective.injOn
  inside _ hi := mem_all.mp hi
  complete z hz := ⟨⟨z,menu hh hz⟩,mem_all.mpr hz,rfl⟩

end BerryTabor.Rare.Box.UnitGrid
