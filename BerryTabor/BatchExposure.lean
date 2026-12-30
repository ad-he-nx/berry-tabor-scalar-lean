module

public import BerryTabor.Batch

@[expose] public section


/-! # One joint exposure for a finite collection of disjoint charts -/
noncomputable section
namespace BerryTabor.Batch
open Probe Filter MeasureTheory Set Topology
open Rare.Box (Point)
open Rare.Box.UnitGrid (Q I point active)

abbrev Keys (m d : ℕ) := Fin m × Index d
abbrev Ω (m d : ℕ) := Keys m d → CoeffVector d
def law (m d : ℕ) : Measure (Ω m d) := Measure.infinitePi (fun _ => vectorLaw d)
instance (m d : ℕ) : IsProbabilityMeasure (law m d) := by unfold law; infer_instance

variable {m d : ℕ}

def draw (ξ : Ω m d) (k : Fin m) : Draw d := fun i => ξ (k,i)

def block (m d : ℕ) (h : ℝ) : Finset (Keys m d) :=
  Finset.univ ×ˢ selected d {0} (dyadicScale h)

abbrev Outside (m d : ℕ) (h : ℝ) := Background (fun _ => CoeffVector d) (block m d h)
def outside (h : ℝ) (ξ : Ω m d) : Outside m d h := fun i => ξ i.val
def bg (m d : ℕ) (h : ℝ) : Measure (Outside m d h) := Measure.infinitePi fun _ => vectorLaw d
instance (m d : ℕ) (h : ℝ) : IsProbabilityMeasure (bg m d h) := by unfold bg; infer_instance

def parts (m d : ℕ) (h : ℝ) : ↥(block m d h) ≃ Fin m × Q d h where
  toFun i := (i.val.1, ⟨i.val.2,(Finset.mem_product.mp i.property).2⟩)
  invFun q := ⟨(q.1,q.2.val),Finset.mem_product.mpr ⟨Finset.mem_univ _,q.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def split (h : ℝ) (ξ : Ω m d) : Outside m d h × (Fin m × Q d h → CoeffVector d) :=
  (outside h ξ, fun q => ξ (q.1,q.2.val))


theorem split_preserves (m d : ℕ) (h : ℝ) :
    MeasurePreserving (split h) (law m d)
      ((bg m d h).prod (Measure.pi fun _ => vectorLaw d)) := by
  let e := parts m d h
  have ha := split_preserving (U := fun _ : Keys m d => CoeffVector d)
    (fun _ => vectorLaw d) (block m d h)
  have he := measurePreserving_piCongrLeft (α := fun _ => CoeffVector d)
    (fun _ => vectorLaw d) e
  have ht := ((MeasurePreserving.id (bg m d h)).prod he).comp ha
  have hh : (fun ξ : Ω m d => (outside h ξ,
      MeasurableEquiv.piCongrLeft (fun _ => CoeffVector d) e ((block m d h).restrict ξ))) =
      split h := by
    funext ξ
    refine Prod.ext rfl ?_
    funext q
    change Equiv.piCongrLeft (fun _ => CoeffVector d) e _ q = _
    rw [Equiv.piCongrLeft_apply_eq_cast,cast_eq]
    rfl
  rw [← hh]
  exact ht

variable {h : ℝ}

def slice (z : Outside m d h) (k : Fin m) : Cube.Other d h := fun i =>
  z ⟨(k,i.val),fun he => i.property (Finset.mem_product.mp he).2⟩

theorem slice_outside (ξ : Ω m d) (k : Fin m) :
    slice (outside h ξ) k = rest _ (draw ξ k) := rfl


variable (H : Fin m → Point d → ℝ) (N : ℕ)

def proposed (ξ : Ω m d) (k : Fin m) := Cube.proposed (H k) N (draw ξ k)

set_option maxHeartbeats 60000 in
def exposure (h : ℝ) (u : Shift (m*d)) : Exposure (law m d) where
  A := Outside m d h
  bg := bg m d h
  Q := Fin m × Q d h
  U _ := CoeffVector d
  law _ := vectorLaw d
  split := split h
  preserving := split_preserves m d h
  I := I d h
  active _ q := active h (shift u q.1) q.2
  activeMeas := by
    intro q i
    by_cases hi : i ∈ active h (shift u q.1) q.2 <;> simp [hi]
  level z q i := Cube.affineLevel (H q.1) N (slice z q.1) q.2 (point h (shift u q.1) i)
  levelMeas := by
    intro q i
    have hz : Measurable fun z : Outside m d h => slice z q.1 :=
      Measurable.of_eval fun i => measurable_pi_apply
        (⟨(q.1,i.val),fun he => i.property (Finset.mem_product.mp he).2⟩ :
          ↥((block m d h : Set (Keys m d))ᶜ))
    have hj : Measurable fun w : Outside m d h × CoeffVector d => (slice w.1 q.1,w.2) :=
      (hz.comp measurable_fst).prodMk measurable_snd
    have hh := (Cube.affineLevel_measurable (H q.1) N q.2 (point h (shift u q.1) i)).comp hj
    exact hh

lemma sample (r : Rare.Box.UnitGrid.Ready h) (ξ : Ω m d) (u : Shift (m*d)) :
    (exposure H N h u).sample ξ = kept (proposed H N ξ) h u := by
  let L := Σ q : Fin m × Q d h, { i // i ∈ active h (shift u q.1) q.2 }
  have he : (fun x : L =>
      Cube.affineLevel (H x.1.1) N (rest _ (draw ξ x.1.1)) x.1.2
        (point h (shift u x.1.1) x.2.val) (ξ (x.1.1,x.1.2.val))) =
      (fun x : L => proposed H N ξ x.1.1 (point h (shift u x.1.1) x.2.val)) := by
    funext x
    exact (Cube.on_core (H x.1.1) N r (draw ξ x.1.1) x.1.2
      (Rare.Box.UnitGrid.mem_active.mp x.2.property)).symm
  exact congrArg (fun f => Spectrum.mk L inferInstance f) he


theorem sizes : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u,
    (exposure H N h u).Sizes (dyadicScale h) (2*d) ((m:ℝ)+1) (3^d) (h^d) := by
  filter_upwards [Rare.Box.UnitGrid.eventually_ready] with h r
  intro u
  constructor
  · change (Fintype.card (Fin m × Q d h) : ℝ) ≤ _
    rw [Fintype.card_prod,Fintype.card_fin,Rare.Box.UnitGrid.count d r.pos,
      Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact ae_of_all _ (fun _ q => Rare.Box.UnitGrid.active_mass r (shift u q.1) q.2)

end BerryTabor.Batch

