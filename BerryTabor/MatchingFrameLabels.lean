module

public import BerryTabor.MatchingFrame

@[expose] public section


/-!
# Reindexing translated and reflected action lattices

The same physical shift is used in each cube. Integral parts are absorbed
in a bijection of frequency labels, and fractional parts give a single
point in the product of the normalized shift cubes.
-/

noncomputable section

namespace BerryTabor.Batch

open Filter MeasureTheory Set Topology
open Rare.Box (Point core Label site)
open Rare.Box.UnitGrid (all point mem_all menu)

variable {m d : ℕ} {L h : ℝ}

namespace Frame

variable (F : Frame d)

/-- Offset in normalized coordinates before reducing modulo the integers. -/
def offset (L h : ℝ) (u : Point d) : Point d :=
  fun i => if F.rev then (F.lo i + L)/h - u i else u i - F.lo i/h

def twist (L h : ℝ) (u : Point d) : Shift d := fun i =>
  ⟨Int.fract (F.offset L h u i),Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

/-- Bijection from normalized integer labels to physical integer labels. -/
def relabel (L h : ℝ) (u : Point d) : Label d ≃ Label d where
  toFun k i := if F.rev then ⌊F.offset L h u i⌋ - k i else k i - ⌊F.offset L h u i⌋
  invFun z i := if F.rev then ⌊F.offset L h u i⌋ - z i else z i + ⌊F.offset L h u i⌋
  left_inv k := by ext i; simp only; split <;> omega
  right_inv k := by ext i; simp only; split <;> omega

theorem chart_site (hL : 0 < L) (hh : 0 < h) (u : Point d) (k : Label d) :
    F.chart L (site (fun i => (F.twist L h u i : ℝ)) (h/L) k) =
      site u h (F.relabel L h u k) := by
  ext i
  have he := Int.floor_add_fract (F.offset L h u i)
  have he' : Int.fract (F.offset L h u i) =
      F.offset L h u i - ⌊F.offset L h u i⌋ := by linarith
  simp only [chart,site,twist,relabel,Equiv.coe_fn_mk,he']
  unfold offset
  split <;> rw [Int.cast_sub] <;> field_simp <;> ring

end Frame

variable (F : Fin m → Frame d)

def twists (L h : ℝ) (u : Point d) : Shift (m*d) :=
  fun i => (F (finProdFinEquiv.symm i).1).twist L h u (finProdFinEquiv.symm i).2

theorem shift_twists (L h : ℝ) (u : Point d) (k : Fin m) :
    shift (twists F L h u) k = (F k).twist L h u := by
  ext i
  simp only [shift,twists,Equiv.symm_apply_apply]

def actions (L : ℝ) (H : Point d → ℝ) (h : ℝ) (u : Point d) :=
  grid (fun k => H ∘ (F k).chart L) (h/L) (twists F L h u)

def ambientSpectrum (Λ : Finset (Label d)) (h : ℝ) (u : Point d)
    (H : Point d → ℝ) : Spectrum :=
  ⟨↥Λ,inferInstance,fun z => H (site u h z.val)⟩

variable {H : Point d → ℝ} {u : Point d}

def label (i : (actions F L H h u).Label) : Label d :=
  (F i.1).relabel L h u i.2.val.val

theorem site_label (hL : 0 < L) (hh : 0 < h) (i : (actions F L H h u).Label) :
    site u h (label F i) =
      (F i.1).chart L (point (h/L) (shift (twists F L h u) i.1) i.2.val) := by
  have he := congrArg (fun v => (F i.1).chart L (point (h/L) v i.2.val))
    (shift_twists F L h u i.1)
  exact ((F i.1).chart_site hL hh u i.2.val.val).symm.trans he.symm

theorem label_inside (hL : 0 < L) (hh : 0 < h) (i : (actions F L H h u).Label) :
    site u h (label F i) ∈ core (F i.1).lo L := by
  rw [site_label F hL hh]
  exact (F i.1).chart_inside hL (mem_all.mp i.2.property)

theorem label_injective (hL : 0 < L) (hh : 0 < h)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L)) :
    Function.Injective (label F (L := L) (H := H) (h := h) (u := u)) := by
  intro i j he
  have hk : i.1 = j.1 := by
    by_contra hn
    have hi := label_inside F hL hh i
    rw [he] at hi
    exact disjoint_left.mp (hd hn) hi (label_inside F hL hh j)
  rcases i with ⟨k,i⟩
  rcases j with ⟨l,j⟩
  change k = l at hk
  subst l
  exact congrArg (Sigma.mk k) (Subtype.ext (Subtype.ext
    ((F k).relabel L h u |>.injective <| he)))

theorem label_complete (H : Point d → ℝ) (hL : 0 < L) (hh : 0 < h) {z : Label d}
    (hz : site u h z ∈ ⋃ i, core (F i).lo L) :
    ∃ i : (actions F L H h u).Label, label F i = z := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  let t := (F k).relabel L h u
  let j := t.symm z
  have hp : site (fun i => (shift (twists F L h u) k i : ℝ)) (h/L) j ∈ core 0 1 := by
    rw [shift_twists,← (F k).chart_preimage hL,mem_preimage,(F k).chart_site hL hh]
    exact (t.apply_symm_apply z).symm ▸ hk
  let i : Rare.Box.UnitGrid.I d (h/L) := ⟨j,menu (div_pos hh hL) hp⟩
  exact ⟨⟨k,⟨i,mem_all.mpr hp⟩⟩,t.apply_symm_apply z⟩

/-- Inclusion into any ambient grid containing all the physical cubes. -/
def retain (H : Point d → ℝ) (hL : 0 < L) (hh : 0 < h)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L))
    {Λ : Finset (Label d)} (hΛ : ∀ z, site u h z ∈ ⋃ i, core (F i).lo L → z ∈ Λ) :
    Retention (ambientSpectrum Λ h u H) (actions F L H h u) where
  embed := {
    toFun := fun i => ⟨label F i,hΛ _ (mem_iUnion.mpr ⟨i.1,label_inside F hL hh i⟩)⟩
    inj' := fun _ _ he => label_injective F hL hh hd
      (congrArg (fun z : ↥Λ => z.val) he)
  }
  level i := congrArg H (site_label F hL hh i)

end BerryTabor.Batch
