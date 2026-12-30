module

public import BerryTabor.ConcentrationAtlas
public import BerryTabor.ConcentrationSplit

@[expose] public section


/-!
# Freezing the entire random perturbation except a finite block

The inactive background is a genuine realization, with the selected
coefficients set to zero. At a retained core, the full realization agrees
on a neighborhood with the frozen realization plus just one affine term.
This allows any Borel rule local in the smooth germ, including finite jets.
-/

open Filter MeasureTheory Topology

noncomputable section

namespace BerryTabor.Probe

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def zeroVector (d : ℕ) : CoeffVector d := fun _ => ⟨0,by norm_num⟩

lemma zero_term (C : Chart d E) (q : Cell d) : C.term q (zeroVector d) = 0 := by
  ext x
  simp [Chart.term,zeroVector]

abbrev Rest (s : Finset (Index d)) := ↥((s : Set (Index d))ᶜ) → CoeffVector d

def rest (s : Finset (Index d)) (ξ : Draw d) : Rest s := fun i => ξ i.val

def freeze (s : Finset (Index d)) (z : Rest s) : Draw d := by
  classical
  exact fun p => if h : p ∈ s then zeroVector d else z ⟨p,h⟩

def restore {s : Finset (Index d)} (p : s) (z : Rest s) (v : CoeffVector d) : Draw d := by
  classical
  exact Function.update (freeze s z) p.val v

theorem restore_same {s : Finset (Index d)} (p : s) (z : Rest s) (v : CoeffVector d) :
    restore p z v p.val = v := by
  simp [restore]

theorem restore_other {s : Finset (Index d)} (p : s) (z : Rest s) (v : CoeffVector d)
    {r : Index d} (hr : r ≠ p.val) : restore p z v r = freeze s z r := by
  simp [restore,hr]

theorem freeze_outside {s : Finset (Index d)} (ξ : Draw d) {r : Index d} (hr : r ∉ s) :
    freeze s (rest s ξ) r = ξ r := by
  simp [freeze,hr,rest]

theorem freeze_inside {s : Finset (Index d)} (z : Rest s) {r : Index d} (hr : r ∈ s) :
    freeze s z r = zeroVector d := by simp [freeze,hr]

theorem continuous_freeze (s : Finset (Index d)) : Continuous (freeze s) := by
  refine continuous_pi fun r => ?_
  by_cases hr : r ∈ s
  · simp only [freeze_inside _ hr]; exact continuous_const
  · simp only [freeze,dite_eq_right hr]
    exact continuous_apply _

theorem continuous_restore {s : Finset (Index d)} (p : s) :
    Continuous (fun w : Rest s × CoeffVector d => restore p w.1 w.2) := by
  refine continuous_pi fun r => ?_
  by_cases hr : r = p.val
  · subst r
    simp only [restore_same]
    exact continuous_snd
  · simp only [restore_other _ _ _ hr]
    exact (continuous_apply r).comp ((continuous_freeze s).comp continuous_fst)

namespace Atlas

variable (A : Atlas d E) (N : ℕ) {ε : ℝ} (hε : 0 < ε)
  {s : Finset (Index d)}

/-- Restoring any one coefficient adds precisely that summand. -/
theorem restore_eq (p : s) (z : Rest s) (v : CoeffVector d) (x : E) :
    ((A.series N hε).realization (restore p z v)).val x =
      ((A.series N hε).realization (freeze s z)).val x + (A.series N hε).term p.val v x := by
  let S := A.series N hε
  change (∑' r, S.term r (restore p z v r) x) =
    (∑' r, S.term r (freeze s z r) x) + S.term p.val v x
  rw [add_comm, ← sub_eq_iff_eq_add,
    ← (S.terms_summable (restore p z v) x).tsum_sub (S.terms_summable (freeze s z) x)]
  rw [tsum_eq_single p.val]
  · rw [restore_same,freeze_inside z p.property]
    have hz : S.term p.val (zeroVector d) x = 0 := by
      rw [show S = _ from rfl,term_eq,zero_term,Pi.zero_apply,mul_zero]
    rw [hz,sub_zero]
  · intro r hr
    rw [restore_other _ _ _ hr,sub_self]

/-- At each site the same-chart condition is automatic by cube geometry.
Other simultaneously exposed charts must either have no cube interior
at the site or have their ambient cutoff vanish nearby. -/
def IsolatedCore (p : s) (x : E) : Prop :=
  (A p.val.1).Core p.val.2 x ∧ ∀ r : s, r.val.1 ≠ p.val.1 →
    (¬ (A r.val.1).Inside r.val.2 x) ∨ (A r.val.1).ψ =ᶠ[𝓝 x] fun _ => 0

variable {charts : Finset ℕ} {j : ℕ} {x : E}

theorem isolated_other (hj : 2 ≤ j) {p : ↥(selected d charts j)}
    (hx : A.IsolatedCore p x) {r : ↥(selected d charts j)} (hr : r ≠ p)
    (v : CoeffVector d) : (A.series N hε).term r.val v =ᶠ[𝓝 x] fun _ => 0 := by
  have hp := (mem_selected.mp p.property).2
  have hs := (mem_selected.mp r.property).2
  have hrj : 2 ≤ r.val.2.1 := hs.symm ▸ hj
  by_cases hn : r.val.1 = p.val.1
  · have ne : p.val.2 ≠ r.val.2 := fun h =>
      hr (Subtype.ext (Prod.ext hn h.symm))
    have he := hx.1.other (hp.trans hs.symm) ne
    filter_upwards [he] with y hy
    rw [term_eq,Chart.term_positive _ hrj,hn,hy,zero_mul,mul_zero,mul_zero]
  · rcases hx.2 r hn with h|h
    · exact A.outside N hε hrj v h
    · filter_upwards [h] with y hy
      rw [term_eq,Chart.term_off _ _ hy,mul_zero]

theorem local_restore (hj : 2 ≤ j) {p : ↥(selected d charts j)}
    (hx : A.IsolatedCore p x) (ξ : Draw d) :
    ((A.series N hε).realization ξ).val =ᶠ[𝓝 x]
      ((A.series N hε).realization (restore p (rest _ ξ) (ξ p.val))).val := by
  let s := selected d charts j
  let S := A.series N hε
  let ξ' := restore p (rest s ξ) (ξ p.val)
  have he : ∀ᶠ y in 𝓝 x, ∀ r : s, S.term r.val (ξ r.val) y = S.term r.val (ξ' r.val) y := by
    rw [eventually_all]
    intro r
    by_cases h : r = p
    · subst r
      simp only [ξ', restore_same]; simp
    · exact (A.isolated_other N hε hj hx h (ξ r.val)).trans
        (A.isolated_other N hε hj hx h (ξ' r.val)).symm
  filter_upwards [he] with y hy
  refine tsum_congr fun r => ?_
  by_cases h : r ∈ s
  · exact hy ⟨r,h⟩
  have hne : r ≠ p.val := fun e => h (e.symm ▸ p.property)
  change S.term r (ξ r) y = S.term r (restore p (rest s ξ) (ξ p.val) r) y
  rw [restore_other _ _ _ hne,freeze_outside _ h]

/-- The selected perturbation is literally affine near the core in normalized
action coordinates, with the rest of the infinite series intact. -/
theorem local_affine (hj : 2 ≤ j) {p : ↥(selected d charts j)}
    (hx : A.IsolatedCore p x) (ξ : Draw d) :
    ((A.series N hε).realization ξ).val =ᶠ[𝓝 x] fun y =>
      ((A.series N hε).realization (freeze (selected d charts j) (rest _ ξ))).val y +
      A.weight N ε p.val.1 * amplitude j * (A p.val.1).affine p.val.2 (ξ p.val) y := by
  have hp := (mem_selected.mp p.property).2
  have hpj : 2 ≤ p.val.2.1 := hp.symm ▸ hj
  filter_upwards [A.local_restore N hε hj hx ξ, A.core N hε hpj (ξ p.val) hx.1] with y hy he
  rw [hy,restore_eq,he,hp]

end Atlas
end BerryTabor.Probe
