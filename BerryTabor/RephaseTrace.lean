module

public import BerryTabor.RephaseMask

@[expose] public section


/-!
# Trace on the local inverse branches

The formula also covers zeros of the amplitude. It applies at every source
point where both prescribed mixed inverse branches return that point.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
open PhaseBridge (Parameter)

variable {d : ℕ} {q p Q P : E d × E d → E d}
    {s t : ℝ} {a : E d × E d} {F : E d → E d}
    {k : ℝ × E d → ℂ} {χ : E d → ℂ} {A : Input d → ℂ}
    {W : Set (Parameter d ℝ)} {ρ : Parameter d ℝ → ℝ} {b : Parameter d ℝ → ℂ}
    (G : Generator q p a t) (H : Generator Q P a s)

def RawTrace (F : E d → E d) (A B : Input d → ℂ) : Prop :=
  ∀ w, G.z (project q p t w) = w → H.z (project Q P s w) = w →
    (A (sourcePoint q Q P s w) = 0 ∧ B (focus q p t w) = 0) ∨
    ∃ m : ℝ, 0 < m ∧ Ratio q p Q P F s t w m ∧
      B (focus q p t w) = multiplier q p Q P s t a * (m • A (sourcePoint q Q P s w))

theorem at_zero (h0 : ∀ u ∈ W, u.2 = 0 →
    b u = ρ u • packed (project q p t a) χ A (u,point G Q P s u.1))
    (w : E d × E d) (hw : G.z (project q p t w) = w)
    (hu : tick (project q p t a) 0 (project q p t w) ∈ W) :
    let u := tick (project q p t a) 0 (project q p t w)
    b u = ρ u • (χ (project q p t w).1 * A (sourcePoint q Q P s w)) := by
  intro u
  rw [h0 u hu rfl]
  simp only [u,tick,point,packed,unpack,add_sub_cancel,hw]
  rfl

theorem trace_of_expand
    (hs : ∀ u ∈ tsupport A, good (q:=q) (p:=p) (t:=t) H F k χ W u)
    (hρ : ∀ u ∈ W, 0 < ρ u ∧ ContDiffAt ℝ ∞ ρ u ∧
      Ratio q p Q P F s t (G.z (project q p t a + u.1)) (ρ u))
    (hb : tsupport b ⊆ W)
    (h0 : ∀ u ∈ W, u.2 = 0 →
      b u = ρ u • packed (project q p t a) χ A (u,point G Q P s u.1)) :
    RawTrace G H F A
      (expand (project q p t a) (multiplier q p Q P s t a) k b) := by
  intro w hg hh
  let u := tick (project q p t a) 0 (project q p t w)
  by_cases hz : A (sourcePoint q Q P s w) = 0
  · left
    refine ⟨hz,?_⟩
    have hu : b u = 0 := by
      by_cases hw : u ∈ W
      · rw [at_zero G h0 w hg hw,hz,mul_zero,smul_zero]
      exact image_eq_zero_of_notMem_tsupport (fun h => hw (hb h))
    change _ * _ * b u = 0
    rw [hu,mul_zero]
  right
  have he := hs _ (subset_closure hz)
  simp only [good,sourcePoint,hh] at he
  have hu : u ∈ W := he.2.2.2
  obtain ⟨hp,_,hr⟩ := hρ _ hu
  rw [show project q p t a + u.1 = project q p t w from add_sub_cancel _ _,hg] at hr
  refine ⟨ρ u,hp,hr,?_⟩
  change k (0,q w) * _ * b u = _
  rw [he.1,one_mul,at_zero G h0 w hg hu,he.2.2.1,one_mul]

end BerryTabor.Canonical.Transport.Rephase
