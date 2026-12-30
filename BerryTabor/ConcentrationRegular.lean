module

public import BerryTabor.ConcentrationQuadratic

@[expose] public section


/-!
# Almost everywhere nondegeneracy in every chart

For each action chart, pull the ambient variation back along a smooth
local section with normalized action coordinates. The initial polynomial
is isolated by the same product splitting as the positive scales. Fubini
then gives both nondegeneracies for almost every action point of every
chart simultaneously, for an arbitrary translated smooth background.
-/

open Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Probe

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint evaluation is continuous even when the ambient E is not locally
compact. Use the uniformly convergent series for order zero. -/
theorem Series.joint_eval (S : Series (fun _ : Index d => CoeffVector d) E) :
    Continuous (fun z : Draw d × E => (S.realization z.1).val z.2) := by
  refine continuous_tsum (f := fun i (z : Draw d × E) => S.term i (z.1 i) z.2)
    (fun i => ?_) (S.summable 0) (fun i z => ?_)
  · have hg : Continuous (fun z : Draw d × E => (z.1 i,z.2)) := by fun_prop
    have hc : Continuous (fun z : Draw d × E =>
        iteratedFDeriv ℝ 0 (S.term i (z.1 i)) z.2) :=
      (S.joint 0 i).comp hg
    simpa only [Function.comp_def,continuousMultilinearCurryFin0_apply,iteratedFDeriv_zero_apply] using
      (continuousMultilinearCurryFin0 ℝ E ℝ).continuous.comp hc
  · simpa only [norm_iteratedFDeriv_zero] using S.estimate 0 i (z.1 i) z.2

theorem single_block (p : Index d)
    {R : Rest {p} → CoeffVector d → Prop}
    (hm : MeasurableSet {w : Rest {p} × CoeffVector d | R w.1 w.2})
    (h : ∀ z, ∀ᵐ v ∂vectorLaw d, R z v) :
    ∀ᵐ ξ ∂draws d, R (rest {p} ξ) (ξ p) := by
  let s : Finset (Index d) := {p}
  let q : s := ⟨p,Finset.mem_singleton_self p⟩
  let μ : Measure (Rest s) := Measure.infinitePi (fun _ => vectorLaw d)
  let ν : Measure (↥s → CoeffVector d) := Measure.pi (fun _ => vectorLaw d)
  let H := split_preserving (U := fun _ : Index d => CoeffVector d)
    (fun _ => vectorLaw d) s
  have he : ∀ᵐ z ∂μ.prod ν, R z.1 (z.2 q) := by
    refine (Measure.ae_prod_iff_ae_ae
      (hm.preimage (measurable_fst.prodMk ((measurable_pi_apply q).comp measurable_snd)))).mpr ?_
    have hp : MeasurePreserving (Function.eval q) ν (vectorLaw d) :=
      measurePreserving_eval (fun _ => vectorLaw d) q
    refine ae_of_all _ fun z => ae_of_ae_map (μ := ν) (p := R z) hp.measurable.aemeasurable ?_
    rw [hp.map_eq]
    exact h z
  refine ae_of_ae_map (μ := draws d) (p := fun z : Rest s × (↥s → CoeffVector d) =>
    R z.1 (z.2 q)) H.measurable.aemeasurable ?_
  unfold draws
  rw [H.map_eq]
  exact he

theorem restore_single (p : Index d) (ξ : Draw d) :
    restore (s := {p}) ⟨p,Finset.mem_singleton_self p⟩ (rest _ ξ) (ξ p) = ξ := by
  ext r
  by_cases hr : r = p
  · subst r
    simp [restore]
  · rw [restore_other _ _ _ hr, freeze_outside ξ (by simpa using hr)]

theorem ae_restore (p : Index d) {P : Draw d → Prop} (hm : MeasurableSet {ξ | P ξ})
    (h : ∀ z, ∀ᵐ v ∂vectorLaw d,
      P (restore (s := {p}) ⟨p,Finset.mem_singleton_self p⟩ z v)) : ∀ᵐ ξ ∂draws d, P ξ := by
  let q : ↥({p} : Finset (Index d)) := ⟨p,Finset.mem_singleton_self p⟩
  have he := single_block p (R := fun z v => P (restore q z v))
    (hm.preimage (continuous_restore q).measurable) h
  filter_upwards [he] with ξ hξ
  simpa only [q,restore_single] using hξ

lemma measurable_section {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : X → Y → Prop} (hp : MeasurableSet {z : X × Y | P z.1 z.2}) (y : Y) :
    MeasurableSet {x | P x y} :=
  hp.preimage (measurable_id.prodMk (measurable_const (a := y)))

open Jets

/-- Smooth local model of the section over an action chart. All identities
are only needed on the open domain of interest. -/
structure Section (C : Chart d E) where
  lift : Action d → E
  smooth : ContDiff ℝ ∞ lift
  domain : Set (Action d)
  isOpen : IsOpen domain
  cutoff : ∀ x ∈ domain, C.ψ (lift x) = 1
  coord : ∀ x ∈ domain, ∀ i, C.coord i (lift x) = x i

namespace Atlas

variable (A : Atlas d E) (N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (D : Section (A n)) (f : Action d → ℝ)

def action (ξ : Draw d) (x : Action d) :=
  f x + ((A.series N hε).realization ξ).val (D.lift x)

lemma action_smooth (hf : ContDiff ℝ ∞ f) (ξ : Draw d) :
    ContDiff ℝ ∞ (A.action N hε n D f ξ) :=
  hf.add (((A.series N hε).realization ξ).smooth.comp D.smooth)

lemma action_regular_meas (hf : ContDiff ℝ ∞ f) :
    MeasurableSet {z : Draw d × Action d | Regular (A.action N hε n D f z.1) z.2} := by
  apply measurable_regular (A.action_smooth N hε n D f hf)
  exact ((hf.continuous.comp continuous_snd).add
    ((A.series N hε).joint_eval.comp
      (continuous_fst.prodMk (D.smooth.continuous.comp continuous_snd)))).measurable

def initial (d n : ℕ) : Index d := (n,⟨0,fun _ => ⟨0,by simp⟩⟩)

theorem local_initial (z : Rest {initial d n}) (v : CoeffVector d)
    {x : Action d} (hx : x ∈ D.domain) :
    A.action N hε n D f (restore (s := {initial d n}) ⟨initial d n,by simp⟩ z v) =ᶠ[𝓝 x]
      shifted (A.action N hε n D f (freeze {initial d n} z)) (A.weight N ε n) (vec v) := by
  filter_upwards [D.isOpen.mem_nhds hx] with y hy
  rw [action,restore_eq,term_eq,Chart.term_initial _ (show (initial d n).2.1 = 0 from rfl)]
  have he : (A n).quadratic v (D.lift y) = quad (vec v) y := by
    simp only [Chart.quadratic,quad,vec,D.coord y hy]
  simp only [initial, D.cutoff y hy,one_mul,he,shifted,action,add_assoc]

theorem regular_pointwise (hf : ContDiff ℝ ∞ f) {x : Action d} (hx : x ∈ D.domain) :
    ∀ᵐ ξ ∂draws d, Regular (A.action N hε n D f ξ) x := by
  refine ae_restore (initial d n) (P := fun ξ => Regular (A.action N hε n D f ξ) x) ?_ ?_
  · exact measurable_section (P := fun ξ y => Regular (A.action N hε n D f ξ) y)
      (A.action_regular_meas N hε n D f hf) x
  intro z
  filter_upwards [shifted_regular (A.action_smooth N hε n D f hf (freeze {initial d n} z))
    (A.weight_pos N hε n).ne' x] with v hv
  exact (regular_iff (A.local_initial N hε n D f z v hx)).mpr hv

theorem regular_ae (hf : ContDiff ℝ ∞ f) :
    ∀ᵐ ξ ∂draws d, ∀ᵐ x ∂volume.restrict D.domain, Regular (A.action N hε n D f ξ) x := by
  rw [Measure.ae_ae_comm (A.action_regular_meas N hε n D f hf)]
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact A.regular_pointwise N hε n D f hf hx

/-- Countably many charts and both nondegeneracies hold for one draw.
The background functions need not depend measurably on any other parameter. -/
theorem regular_all (D : ∀ n, Section (A n)) (f : ℕ → Action d → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) :
    ∀ᵐ ξ ∂draws d, ∀ n, ∀ᵐ x ∂volume.restrict (D n).domain,
      Regular (A.action N hε n (D n) (f n) ξ) x :=
  ae_all_iff.mpr fun n => A.regular_ae N hε n (D n) (f n) (hf n)

end Atlas
end BerryTabor.Probe
