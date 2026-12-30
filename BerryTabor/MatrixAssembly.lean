module

public import BerryTabor.CanonicalRapid
public import BerryTabor.MatrixGluing
public import BerryTabor.RareFourierRecover
public import BerryTabor.RareFastFourier

@[expose] public section


/-!
# Finite assembly of graph compressions

Mixed ordered products may have complex Weyl coefficients. Retain their full
matrix bounds during assembly and use self-adjointness only for the total
compression. The estimates for individual cross terms are inputs.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular UnitAddTorus
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {d K : ℕ} {θ : Offset d} {s : Amplitudes d}
    {A L : Map (Angular.Physical d) Y} {p : Series d}
    {ι κ : Type*} [Fintype ι] [Fintype κ]

def mixedEntry (K : ℕ) (θ : Offset d) (p : Series d) (h : ℝ) (z w : Label d) : ℂ :=
  ∑ i ∈ Finset.range K, (h:ℂ)^i *
    p i () (mid θ h (integerAction d w) () (integerAction d z)) (integerAction d w)

structure Mixed (K : ℕ) (θ : Offset d) (A L : Map (Angular.Physical d) Y) (p : Series d) :
    Prop where
  nice : ∀ i, RapidModes (p i)
  uniform : ∀ i, RapidModes.Uniform (p i)
  trunc : ∀ i, K ≤ i → p i = 0
  error : ∃ B : Label d → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
      ‖inner ℂ (A h (mFourierLp 2 (z+w))) (L h (mFourierLp 2 z)) -
        mixedEntry K θ p h z w‖ ≤ B w * h^K

theorem mixedEntry_sum (K : ℕ) (θ : Offset d) (q : ι → Series d) (h : ℝ) (z w : Label d) :
    mixedEntry K θ (∑ i, q i) h z w = ∑ i, mixedEntry K θ (q i) h z w := by
  unfold mixedEntry
  simp only [Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem Mixed.sum {C : ι → Map (Angular.Physical d) Y} {D : κ → Map (Angular.Physical d) Y}
    {q : ι → κ → Series d} (h : ∀ i j, Mixed K θ (C i) (D j) (q i j)) :
    Mixed K θ (∑ i, C i) (∑ j, D j) (∑ i, ∑ j, q i j) where
  nice k := by
    simp only [Finset.sum_apply]
    exact RapidModes.sum _ fun i _ => RapidModes.sum _ fun j _ => (h i j).nice k
  uniform k := by
    simp only [Finset.sum_apply]
    exact RapidModes.Uniform.sum _ fun i _ => RapidModes.Uniform.sum _ fun j _ =>
      (h i j).uniform k
  trunc k hk := by
    simp only [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => (h i j).trunc k hk
  error := by
    choose B hB hb he using fun i j => (h i j).error
    refine ⟨fun w => ∑ i, ∑ j, B i j w, ?_, ?_, ?_⟩
    · exact summable_sum fun i _ => summable_sum fun j _ => hB i j
    · exact fun w => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hb i j w
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with t ht z w
    simp only [Finset.sum_apply,sum_apply, mixedEntry_sum,Finset.sum_mul]
    rw [sum_inner]
    simp only [inner_sum,← Finset.sum_sub_distrib]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ht i j z w)

theorem mixedEntry_coefficients (K : ℕ) (θ : Offset d) (s : Amplitudes d)
    (h : ℝ) (z w : Label d) :
    mixedEntry K θ (coefficients K s) h z w = entry K θ s h z w := by
  unfold mixedEntry entry
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coefficients,truncate,ite_eq_left (Finset.mem_range.mp hi),modes_apply,label_integerAction]

variable [CompleteSpace Y]

theorem Matrices.mixed (ht : Matrices K θ (pair A L) s)
    (hs : ∀ i < K, Regular (s i)) : Mixed K θ A L (coefficients K s) where
  nice := coeff_rapid hs
  uniform := coeff_uniform hs
  trunc i hi := by simp [coefficients,truncate,not_lt.mpr hi]
  error := by simpa only [mixedEntry_coefficients] using matrices_pair.mp ht

theorem Mixed.rep (h : Mixed K θ A L p) :
    RapidModes.Represents θ K (pair (fourier A) (fourier L)) p where
  nice := h.nice
  uniform := h.uniform
  trunc := h.trunc
  error := by
    obtain ⟨B,hB,hb,hh⟩ := h.error
    apply torus_remainder hB hb
    filter_upwards [hh] with t hv z w
    have him : inner ℂ (e () (integerAction d (z+w)))
        (expand θ K p t (e () (integerAction d z))) = mixedEntry K θ p t z w := by
      rw [integerAction_add,RapidModes.expand_entry θ t K h.nice,mixedEntry]
    rw [Pi.sub_apply,sub_apply,inner_sub_right,him,pair,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
      fourier_apply,fourier_apply]
    exact hv z w

theorem recover_mode {a : Modes Unit (Space d) (lattice d)} (ha : RapidModes a)
    (hu : RapidModes.Uniform a) (hh : Toroidal.adj a = a) :
    ∃ f : Space d → Angle d → ℝ, Regular f ∧ modes f = a := by
  have hf : PhaseShift.Fast (fun k : lattice d => fun x => a () x k) := by
    refine ⟨fun k => (ha.good k).smooth (),fun n N => ?_⟩
    obtain ⟨B,hB,_,hb⟩ := ha.dominated n N
    exact ⟨B,hB,fun k x => hb k () x⟩
  have hr (x : Space d) : ∃ f : Angle d → ℝ, Continuous f ∧ ∀ w,
      a () x (integerAction d w) = mFourierCoeff (fun t => (f t : ℂ)) w := by
    apply recover (fun w => a () x (integerAction d w))
    · exact (integerAction d).summable_iff.mpr (hf.summable x).norm
    · intro w
      have hn : integerAction d (-w) = -integerAction d w := by
        apply eq_neg_of_add_eq_zero_left
        rw [← integerAction_add,neg_add_cancel]
        exact add_left_cancel (a := integerAction d 0)
          (by rw [← integerAction_add,add_zero,add_zero])
      rw [hn]
      have hv := congrFun (congrFun (congrFun hh ()) x) (-integerAction d w)
      simpa only [Toroidal.adj,neg_neg] using hv.symm
  choose f hc he using hr
  have hm : modes f = a := by
    funext j x k
    cases j
    obtain ⟨w,rfl⟩ := (integerAction d).surjective k
    rw [modes_apply,label_integerAction]
    exact (he x w).symm
  refine ⟨f,regular_of_fast hc ?_ ?_,hm⟩
  · obtain ⟨K,hK,hs⟩ := hu ()
    refine ⟨K,hK,fun x hx t => ?_⟩
    have hz : (fun v => (f x v : ℂ)) = fun _ => (0:ℂ) := by
      apply fourier_unique (Complex.continuous_ofReal.comp (hc x)) continuous_const
      intro w
      rw [Function.comp_def,← he,hs _ _ hx,fourier_constant]
      simp
    exact Complex.ofReal_injective (by simpa using congrFun hz t)
  · simp_rw [← he,Equiv.apply_symm_apply]
    exact hf

omit [CompleteSpace Y] in
theorem Graph.sum {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {P : ℝ → Y →ₗ.[ℂ] Y} {C D : ι → Map F Y} (h : ∀ i, Graph P (C i) (D i)) :
    Graph P (∑ i, C i) (∑ i, D i) := by
  refine ⟨?_⟩
  filter_upwards [eventually_all.mpr fun i => (h i).acts] with t ht x
  simp only [Finset.sum_apply,sum_apply]
  have hg (i) : (C i t x, D i t x) ∈ (P t).graph := by
    obtain ⟨hx,he⟩ := ht i x
    exact (LinearPMap.image_iff hx).mp he.symm
  have he : (∑ i, (C i t x,D i t x)) = (∑ i, C i t x,∑ i, D i t x) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]
  have hsum := (P t).graph.sum_mem (t := Finset.univ) fun i _ => hg i
  rw [he] at hsum
  have hx := LinearPMap.mem_domain_of_mem_graph hsum
  exact ⟨hx,((LinearPMap.image_iff hx).mpr hsum).symm⟩

theorem Mixed.matrices (h : Mixed K θ A L p)
    (ht : ∀ᶠ t : ℝ in 𝓝[>] 0, IsSelfAdjoint (pair (fourier A) (fourier L) t)) :
    ∃ s : Amplitudes d, (∀ i, Regular (s i)) ∧ Matrices K θ (pair A L) s ∧
      coefficients K s = p := by
  let T := pair (fourier A) (fourier L)
  have he : Remainder K (T - star T) := by
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [ht] with t hh
    rw [Pi.sub_apply,Pi.star_apply,show star (T t) = T t from hh,sub_self,norm_zero,zero_mul]
  have hh (i : ℕ) : Toroidal.adj (p i) = p i :=
    congrFun ((h.rep.star.perturb he).unique h.rep) i
  choose s hs hv using fun i => recover_mode (h.nice i) (h.uniform i) (hh i)
  have hc : coefficients K s = p := by
    funext i
    rw [coefficients,truncate]
    split
    · exact hv i
    · exact (h.trunc i (by omega)).symm
  refine ⟨s,hs,matrices_pair.mpr ?_,hc⟩
  have hh' := h.error
  rw [← hc] at hh'
  simpa only [mixedEntry_coefficients] using hh'

/-- The angular estimate retains the exact (possibly cancelling) sum of
the ordered symbols, so leading and germ tests can be done on that sum. -/
def Realized (K : ℕ) (θ : Offset d) (A L : Map (Angular.Physical d) Y) (p : Series d) : Prop :=
  ∃ s : Amplitudes d, (∀ i, Regular (s i)) ∧ Matrices K θ (pair A L) s ∧ coefficients K s = p

theorem Mixed.gram (h : Mixed K θ A A p) : Realized K θ A A p :=
  h.matrices (Eventually.of_forall fun t => congrFun
    (show star (pair (fourier A) (fourier A)) = _ from gram_self (fourier A)) t)

/-- Assemble the three compression tests for the sum of a finite family
of local graph maps on a common action chart. No symmetry of mixed symbols
or orthogonality of different pieces is assumed. -/
theorem Mixed.assembly {P : ℝ → Y →ₗ.[ℂ] Y}
    {C D : ι → Map (Angular.Physical d) Y} {g e s : ι → ι → Series d}
    (hp : ∀ᶠ t : ℝ in 𝓝[>] 0, IsSelfAdjoint (P t)) (h : ∀ i, Graph P (C i) (D i))
    (hg : ∀ i j, Mixed (order d) θ (C i) (C j) (g i j))
    (he : ∀ i j, Mixed (order d) θ (C i) (D j) (e i j))
    (hs : ∀ i j, Mixed 1 θ (D i) (D j) (s i j)) :
    Graph P (∑ i, C i) (∑ i, D i) ∧
    Realized (order d) θ (∑ i, C i) (∑ i, C i) (∑ i, ∑ j, g i j) ∧
    Realized (order d) θ (∑ i, C i) (∑ i, D i) (∑ i, ∑ j, e i j) ∧
    Realized 1 θ (∑ i, D i) (∑ i, D i) (∑ i, ∑ j, s i j) := by
  have ht := Graph.sum h
  exact ⟨ht, (Mixed.sum hg).gram, (Mixed.sum he).matrices (ht.fourier.self hp),
    (Mixed.sum hs).gram⟩

theorem Mixed.bound (h : Mixed K θ A A p) : small 0 A := by
  obtain ⟨s,hs,hm,_⟩ := h.gram
  exact hm.bound (fun i _ => hs i)

/-- The normalized chart construction can test the leading and local
symbol identities directly on the sums of Fourier coefficients. -/
def Mixed.chart {P : ℝ → Y →ₗ.[ℂ] Y} {S U : Set (Space d)} {q : Series d}
    {C D : ι → Map (Angular.Physical d) Y} {g e s : ι → ι → Series d}
    (ho : IsOpen U) (hu : S ⊆ U) (h : ∀ i, Graph P (C i) (D i))
    (hg : ∀ i j, Mixed (order d) θ (C i) (C j) (g i j))
    (he : ∀ i j, Mixed (order d) θ (C i) (D j) (e i j))
    (hs : ∀ i j, Mixed 1 θ (D i) (D j) (s i j))
    (hunit : UnitOn (∑ i, ∑ j, g i j) U)
    (hgram : ∀ x ∈ S, ∀ k < order d, RapidModes.AgreeAt () () x
      ((∑ i, ∑ j, g i j) k) (p k))
    (henergy : ∀ x ∈ S, ∀ k < order d, RapidModes.AgreeAt () () x
      ((∑ i, ∑ j, e i j) k) (q k))
    (hf : PhaseShift.Frame U θ (∑ i, C i) (∑ i, D i)) : Chart P S p q where
  D := U
  opened := ho
  collar := hu
  θ := θ
  A := fourier (∑ i, C i)
  L := fourier (∑ i, D i)
  graph := (Graph.sum h).fourier
  g := ∑ i, ∑ j, g i j
  c := ∑ i, ∑ j, e i j
  gram := (Mixed.sum hg).rep
  energy := (Mixed.sum he).rep
  principal := hunit
  gram_germ := hgram
  energy_germ := henergy
  elliptic a := by
    obtain ⟨χ,hχ,hc,hin,hn⟩ := RapidModes.smooth_smaller a.compact
      (U := U) (fun _ hx => ho.mem_nhds (a.inside hx))
    let b : RapidModes.TestCut U := ⟨χ,hχ,hc,hin⟩
    have hg' := Mixed.sum hg
    obtain ⟨R,hR⟩ := hf.kernels ho hg'.bound b
    exact ⟨b,hn,R.elliptic hg'.bound (Mixed.sum hs).bound (by unfold order; omega)
      hg'.rep hunit ho b hR⟩

end BerryTabor.Polar

namespace BerryTabor.Canonical.Window.Column.Product
open Stationary Toroidal IntegralActions
variable {m : ℕ} {t : ℝ} {q p : E m × E m → E m}
    {r : E m × E m} {F : Patch q p r t} {W : Window F}
    {C D : W.Column} (R : Product C D)

/-- Preserve the complex expansion of two possibly distinct columns
in the same window, without imposing symmetry on their product. -/
def mixedSeries (K : ℕ) : Polar.Series m :=
  Polar.truncate K (fun j _ x k => R.series.coeff j x ((integerAction m).symm k))

theorem mixed (θ : Offset m) (K : ℕ) :
    Polar.Mixed K θ (C.A θ) (D.A θ) (R.mixedSeries K) where
  nice j := by
    rw [mixedSeries,Polar.truncate]
    split
    · obtain ⟨U,hU,hs⟩ := R.supported j
      refine ⟨fun k => ⟨fun _ => (R.fast j).smooth k,fun _ => ?_⟩,fun n N => ?_⟩
      · exact HasCompactSupport.of_support_subset_isCompact hU
          fun x hx => by_contra fun hn => hx (hs x hn _)
      · obtain ⟨B,hB,hb⟩ := (R.fast j).bound n N
        refine ⟨∑' k, ‖B k‖,tsum_nonneg (fun _ => norm_nonneg _),fun _ x k => ?_⟩
        exact (hb k x).trans ((le_abs_self (B k)).trans
          (hB.norm.le_tsum k (fun i _ => norm_nonneg _)))
    · exact RapidModes.zero
  uniform j := by
    rw [mixedSeries,Polar.truncate]
    split
    · obtain ⟨U,hU,hs⟩ := R.supported j
      exact fun _ => ⟨U,hU,fun _ x hx => hs x hx _⟩
    · exact RapidModes.Uniform.zero
  trunc i hi := by simp [mixedSeries,Polar.truncate,not_lt.mpr hi]
  error := by
    obtain ⟨B,hB,hb,he⟩ := R.expansion K
    refine ⟨B,hB,hb,?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with h (hh : 0 < h) (h1 : h < 1) z w
    have hu : Polar.mixedEntry K θ (R.mixedSeries K) h z w =
        ∑ i ∈ Finset.range K, (h:ℂ)^i * R.series.coeff i (Stationary.midpoint θ h z w) w := by
      unfold Polar.mixedEntry
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mixedSeries,Polar.truncate,ite_eq_left (Finset.mem_range.mp hi),Equiv.symm_apply_apply,Stationary.midpoint]
    rw [hu]
    exact he θ h hh h1.le z w

/-- For arbitrary finite lists in one window, all cross products exist.
The same coefficient series works for every twist. -/
theorem family_mixed {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → W.Column) (D : κ → W.Column) (K : ℕ) :
    ∃ p : Polar.Series m, ∀ θ : Offset m, Polar.Mixed K θ
      (∑ i, (C i).A θ) (∑ j, (D j).A θ) p := by
  let R (i : ι) (j : κ) := Classical.choice ((C i).product (D j))
  exact ⟨∑ i, ∑ j, (R i j).mixedSeries K, fun θ =>
    Polar.Mixed.sum (fun i j => (R i j).mixed θ K)⟩

/-- Real matrix expansion of the Gram operator of a finite column sum. -/
theorem family_gram {ι : Type*} [Fintype ι] (C : ι → W.Column) (K : ℕ) (θ : Offset m) :
    ∃ s : Polar.Amplitudes m, (∀ i, Angular.Regular (s i)) ∧
      Polar.Matrices K θ (Polar.pair (∑ i, (C i).A θ) (∑ i, (C i).A θ)) s := by
  obtain ⟨_,h⟩ := family_mixed C C K
  obtain ⟨s,hs,hm,_⟩ := (h θ).gram
  exact ⟨s,hs,hm⟩

end BerryTabor.Canonical.Window.Column.Product
