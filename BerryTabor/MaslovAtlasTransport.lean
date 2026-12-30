module

public import BerryTabor.MaslovTransport

@[expose] public section


/-!
# Simultaneous solution of the shear and deck phase rules

On the open part of each local frame where A+tB is invertible, construct
locally constant fourth roots of unity. The ratio on translated overlaps
is the product of the relative signature phase and a single deck character.
No spectral labeling on the overlap is used.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix Set Topology Filter Real

variable {ι J X Λ : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
    [AddCommGroup Λ] {T : Translations Λ X}

def Lift.holonomy {g : X → Circle} (f : Lift T g) : AddChar Λ Circle :=
  (quarter f.index)⁻¹

namespace Atlas
variable {C : Atlas T J ι} (f : Lift T C.gauss)
    {i j : J} {x : X} {t s : ℝ}

def regular (C : Atlas T J ι) (i : J) (t : ℝ) : Set X :=
  {x | x ∈ C.U i ∧ (C.A i x + t • C.B i x).det ≠ 0}

theorem isOpen_regular (C : Atlas T J ι) (i : J) (t : ℝ) :
    IsOpen (C.regular i t) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hu := (C.isOpen i).mem_nhds hx.1
  have ha := (C.contA i).continuousAt hu
  have hb := (C.contB i).continuousAt hu
  have hd : ContinuousAt (fun y => (C.A i y + t • C.B i y).det) x :=
    continuous_id.matrix_det.continuousAt.comp (ha.add (hb.const_smul t))
  exact inter_mem hu (hd.eventually_ne hx.2)

def value (hx : x ∈ C.regular i t) :=
  weight (f.arg x) (C.lagrangian i x hx.1) hx.2

theorem fourth (hx : x ∈ C.regular i t) : value f hx ^ 4 = 1 :=
  weight_fourth _ _ ((congrArg (fun z : Circle => (z : ℂ)) (f.projects x)).trans
    (C.local_eq hx.1))

theorem locally_constant (hx : x ∈ C.regular i t) :
    ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ C.regular i t, value f hy = value f hx := by
  have ha := (C.contA i).mono (show C.regular i t ⊆ C.U i from fun _ h => h.1)
  have hb := (C.contB i).mono (show C.regular i t ⊆ C.U i from fun _ h => h.1)
  have he : ∀ᶠ y : C.regular i t in 𝓝 (⟨x,hx⟩ : C.regular i t), value f y.property = value f hx :=
    weight_locally_constant (a := (C.regular i t).domRestrict (C.A i))
      (b := (C.regular i t).domRestrict (C.B i)) (F := f.arg ∘ Subtype.val)
      (fun y => C.lagrangian i y.val y.property.1) (fun y => y.property.2)
      (continuousOn_iff_continuous_domRestrict.mp ha)
      (continuousOn_iff_continuous_domRestrict.mp hb)
      (f.continuous.comp continuous_subtype_val)
      (fun y => (congrArg (fun z : Circle => (z : ℂ)) (f.projects y.val)).trans
        (C.local_eq y.property.1)) ⟨x,hx⟩
  have hm := (C.isOpen_regular i t).mem_nhds hx
  obtain ⟨S,hS,hsub⟩ := (mem_nhds_subtype (C.regular i t) ⟨x,hx⟩ _).mp he
  filter_upwards [hm,hS] with y hy hsy
  exact ⟨hy,hsub (show (⟨y,hy⟩ : C.regular i t) ∈ Subtype.val ⁻¹' S from hsy)⟩

theorem transferred (k : Λ) (hi : x ∈ C.regular i t)
    (hj : T.shift k x ∈ C.regular j t) :
    value f hj = value f hi * f.holonomy k := by
  obtain ⟨S,R,hs,hr,h₁,h₂⟩ := C.overlap k i j x hi.1 hj.1
  rw [Lift.holonomy, AddChar.inv_apply']
  exact (weight_change _ (C.lagrangian i x hi.1) hi.2 (C.lagrangian j _ hj.1) hj.2
    S R hs hr h₁ h₂).trans (weight_deck f k x (C.lagrangian i x hi.1) hi.2)

/-- The target regularity suffices to obtain source regularity in a
second projection. -/
theorem pullback_regular (k : Λ) (hi : x ∈ C.U i) (hj : T.shift k x ∈ C.regular j s) :
    x ∈ C.regular i s := by
  obtain ⟨S,R,hs,hr,h₁,h₂⟩ := C.overlap k i j x hi hj.1
  have hh : C.A j (T.shift k x) + s • C.B j (T.shift k x) = S * (C.A i x + s • C.B i x) * R := by
    rw [h₁, h₂, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hn := hj.2
  rw [hh, det_mul, det_mul] at hn
  exact ⟨hi,(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2⟩

/-- All labels, charts and regular shears use the very same holonomy.
The relative signature is evaluated on any graph normal form of the source. -/
theorem stationary_transition (k : Λ) (hi : x ∈ C.regular i t)
    (hj : T.shift k x ∈ C.regular j s) (hne : s-t ≠ 0) {u : ι → ℝ}
    (N : Normal (C.A i x) (C.B i x) t u) :
    value f hj = value f hi * Circle.exp (π/4 * relativeSignature t s u) * f.holonomy k := by
  have hs := pullback_regular k hi.1 hj
  rw [transferred f k hs hj]
  exact congrArg (· * f.holonomy k) (weight_jump (f.arg x)
    (C.lagrangian i x hi.1) hi.2 hs.2 hne N)

end Atlas
end BerryTabor.Canonical.Maslov
