module

public import BerryTabor.ConcentrationFreeze
public import BerryTabor.ConcentrationTrial
public import BerryTabor.RareGrid

@[expose] public section


/-!
# Concrete local rules and their exposed spectra

Every rule is a Borel function on smooth perturbations, local at a site.
The kept labels may be selected from the frozen background. At scale j
the product exposure has the same spectrum as applying all local rules
to the one original realization. We also count labels in a normalized cube.
-/

open Filter MeasureTheory Topology

noncomputable section

namespace BerryTabor.Probe

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed collection of charts sampled at one scale, with a finite menu
of possible labels per cell. A rule may already include a fixed background. -/
structure Sites (A : Atlas d E) (charts : Finset ℕ) (j : ℕ) where
  I : Type
  [fI : Fintype I]
  [decI : DecidableEq I]
  point : ↥(selected d charts j) → I → E
  active : Rest (selected d charts j) → ↥(selected d charts j) → Finset I
  activeMeas : ∀ p i, MeasurableSet {z | i ∈ active z p}
  core : ∀ z p i, i ∈ active z p → A.IsolatedCore p (point p i)
  rule : ↥(selected d charts j) → I → Variation E → ℝ
  measurable : ∀ p i, Measurable (rule p i)
  depends : ∀ p i (f g : Variation E), f.val =ᶠ[𝓝 (point p i)] g.val → rule p i f = rule p i g

attribute [instance] Sites.fI Sites.decI

namespace Sites

variable {A : Atlas d E} {charts : Finset ℕ} {j : ℕ}
  (S : Sites A charts j) (N : ℕ) {ε : ℝ} (hε : 0 < ε)

def levels (z : Rest (selected d charts j)) (p : ↥(selected d charts j)) (i : S.I)
    (v : CoeffVector d) := S.rule p i ((A.series N hε).realization (restore p z v))

theorem levels_measurable (p : ↥(selected d charts j)) (i : S.I) :
    Measurable (fun w : Rest (selected d charts j) × CoeffVector d =>
      S.levels N hε w.1 p i w.2) :=
  (S.measurable p i).comp
    ((A.series N hε).continuous_realization.comp (continuous_restore p)).measurable

def exposure : Exposure (draws d) :=
  expose (V := fun _ : Index d => CoeffVector d) (fun _ => vectorLaw d)
    (selected d charts j) S.active S.activeMeas (S.levels N hε) (S.levels_measurable N hε)

def full (ξ : Draw d) : Spectrum where
  Label := Σ p, { i // i ∈ S.active (rest _ ξ) p }
  finite := inferInstance
  level x := S.rule x.1 x.2.val ((A.series N hε).realization ξ)

theorem sample_eq (hj : 2 ≤ j) (ξ : Draw d) :
    (S.exposure N hε).sample ξ = S.full N hε ξ := by
  let L := Σ p, { i // i ∈ S.active (rest _ ξ) p }
  have he : (fun x : L => S.levels N hε (rest _ ξ) x.1 x.2.val (ξ x.1.val)) =
      (fun x : L => S.rule x.1 x.2.val ((A.series N hε).realization ξ)) := by
    funext x
    exact (S.depends x.1 x.2.val _ _ (A.local_restore N hε hj (S.core _ _ _ x.2.property) ξ)).symm
  exact congrArg (fun f => Spectrum.mk L inferInstance f) he

/-- A common physical side bound B on the charts. Coordinate differences
cancel the lattice shift, whatever its value. -/
def Lattice (B h : ℝ) : Prop :=
  ∀ p, ∃ (m : S.I → Fin d → ℤ) (L : ℝ), 0 < L ∧ L ≤ B ∧ ∀ z,
    Set.InjOn m (S.active z p) ∧
    ∀ i ∈ S.active z p, ∀ l ∈ S.active z p, ∀ k,
      h * ((m i k : ℝ) - m l k) =
        L * ((A p.val.1).coord k (S.point p i) - (A p.val.1).coord k (S.point p l))

theorem active_bound {h B : ℝ} (hj : 0 < j) (hh : 0 < h) (hs : h ≤ B / (j : ℝ)^2)
    (hl : S.Lattice B h) (z : Rest (selected d charts j)) (p : ↥(selected d charts j)) :
    ((S.active z p).card : ℝ) * h^d ≤ (3*B)^d / (j : ℝ)^(2*d) := by
  obtain ⟨m,L,hL,hB,hz⟩ := hl p
  rcases (S.active z p).eq_empty_or_nonempty with hem|⟨l,hmem⟩
  · rw [hem,Finset.card_empty,Nat.cast_zero,zero_mul]
    have := hL.trans_le hB
    positivity
  have hc : (S.active z p).card ≤
      (Fintype.piFinset (fun k => Rare.Grid.intBall (m l k) (B / (j : ℝ)^2 / h))).card := by
    refine Finset.card_le_card_of_injOn m ?_ (hz z).1
    intro i hi
    refine Fintype.mem_piFinset.mpr fun k => Rare.Grid.mem_intBall ?_
    have hp := (mem_selected.mp p.property).2
    have hu := (S.core z p i hi).1.inside k
    have hv := (S.core z p l hmem).1.inside k
    have hd := p.val.2.side_length (hp.symm ▸ hj) k
    rw [hp] at hd
    rw [le_div_iff₀ hh,mul_comm,← abs_of_pos hh,← abs_mul,
      (hz z).2 _ hi _ hmem k,abs_mul,abs_of_pos hL]
    have hgap : |(A p.val.1).coord k (S.point p i) - (A p.val.1).coord k (S.point p l)|
        ≤ 1 / (j : ℝ)^2 := by rw [abs_le]; constructor <;> linarith
    apply (mul_le_mul hB hgap (abs_nonneg _) (hL.le.trans hB)).trans
    rw [← mul_div_assoc,mul_one]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (pow_nonneg hh.le d)).trans ?_
  apply (Rare.Grid.transverse_count _ hh hs).trans
  rw [← mul_div_assoc,div_pow,pow_mul]

theorem sizes {h B : ℝ} (hj : 0 < j) (hh : 0 < h) (hs : h ≤ B / (j : ℝ)^2)
    (hl : S.Lattice B h) :
    (S.exposure N hε).Sizes j (2*d) charts.card ((3*B)^d) (h^d) := by
  constructor
  · change (Fintype.card ↥(selected d charts j) : ℝ) ≤ _
    rw [Fintype.card_coe,selected_count d charts hj,Nat.cast_mul,Nat.cast_pow]
  · exact ae_of_all _ (S.active_bound hj hh hs hl)

/-- Exponential decay of h beats every fixed polynomial loss in its
dyadic scale. -/
theorem dyadic_small {B : ℝ} (hB : 0 < B) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), h ≤ B / (dyadicScale h : ℝ)^k := by
  have hh : Tendsto (fun j : ℕ => (j : ℝ)^k * dyadic j) atTop (𝓝 0) := by
    simpa [dyadic, one_div, inv_pow] using
      (summable_pow_mul_geometric_of_norm_lt_one k
        (by norm_num : ‖(1 : ℝ)/2‖ < 1)).tendsto_atTop_zero
  filter_upwards [dyadicScale_tendsto.eventually (hh.eventually (gt_mem_nhds hB)),
      dyadicScale_tendsto.eventually (eventually_gt_atTop 0),
      self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with h hx hj h0 h1
  have hu := (dyadicScale_mem h0 (le_of_lt h1)).2
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (le_of_lt hx)

/-- Direct connection of the local Borel rules to the trial definition.
The exposure size bounds are consequences of the lattice coordinates. -/
theorem trial {a b B : ℝ} (hab : a < b) (p : Test) (hd : 1 ≤ d)
    (hc : charts.Nonempty) (hB : 0 < B) {good : Draw d → Prop}
    {X : Draw d → ℝ → Spectrum} {r : Draw d → Profile}
    (T : ∀ h : ℝ, Sites A charts (dyadicScale h))
    (hgrid : ∀ᶠ h in 𝓝[>] (0 : ℝ), (T h).Lattice B h)
    (hgood : ∀ᵐ ξ ∂draws d, good ξ →
      SmallBlocks (Band.physical hab) (r ξ) p d
          (fun h => ((T h).exposure N hε).realized ξ) ∧
        MeshCoupled d (X ξ) (fun h => (T h).full N hε ξ)) :
    Trial (draws d) good d X r p hab := by
  have hp : 0 < charts.card := Finset.card_pos.mpr hc
  refine Trial.of_exposures (fun h => (T h).exposure N hε) hab p
    (by positivity : (0 : ℝ) < charts.card) (by positivity : (0 : ℝ) < (3*B)^d)
    (show 2 ≤ 2*d by omega) ?_ ?_
  · filter_upwards [hgrid,dyadic_small hB 2,dyadicScale_tendsto.eventually
      (eventually_gt_atTop 0),self_mem_nhdsWithin] with h hg hs hj hh
    exact (T h).sizes N hε hj hh hs hg
  · filter_upwards [hgood] with ξ hξ
    intro hg
    obtain ⟨hb,M,K,hM,he⟩ := hξ hg
    refine ⟨hb,M,K,hM,fun η hη => ?_⟩
    filter_upwards [he η hη, (dyadicScale_tendsto.comp (meshPoint_tendsto d)).eventually
        (eventually_ge_atTop 2)] with h hh hj
    rw [(T _).sample_eq N hε hj]
    exact hh

end Sites
end BerryTabor.Probe
