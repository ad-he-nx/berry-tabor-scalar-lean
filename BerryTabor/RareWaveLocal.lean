module

public import BerryTabor.RareWaveSupport
public import BerryTabor.ConcentrationFamily

@[expose] public section


/-!
# Germ-local families of toroidal coefficients

The rule may depend on the jets in a single chart. Every derivative with
respect to a finite-dimensional auxiliary variable and the action variables
varies continuously with an additional topological parameter. The property
is stable under taking action derivatives and finite Weyl products.
-/

open Filter Set Topology
open scoped ContDiff Classical

noncomputable section

namespace BerryTabor.Toroidal
open Symbol

variable {E J F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Background (J E : Type) := J → E → ℝ

structure Local (p : Background J E → J → E → F) : Prop where
  germ : ∀ {H H' : Background J E} {j x}, H j =ᶠ[𝓝 x] H' j → p H j x = p H' j x
  family : ∀ {Z Y : Type} [TopologicalSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Z → Y → Background J E}, (∀ j, Cube.Family (fun z (r : Y × E) => H z r.1 j r.2)) →
      ∀ j, Cube.Family (fun z (r : Y × E) => p (H z r.1) j r.2)

namespace Local

variable {p q : Background J E → J → E → F}

theorem input : Local (fun H : Background J E => H) :=
  ⟨fun he => he.eq_of_nhds,fun hh => hh⟩

theorem constant {u : J → E → F} (hu : ∀ j, ContDiff ℝ ∞ (u j)) :
    Local (fun _ : Background J E => u) :=
  ⟨fun _ => rfl,fun _ j => Cube.Family.constant ((hu j).comp contDiff_snd)⟩

theorem zero : Local (0 : Background J E → J → E → F) :=
  constant (u := 0) fun _ => contDiff_const

theorem comp (hp : Local p) {u : F → G} (hu : ContDiff ℝ ∞ u) :
    Local (fun H j x => u (p H j x)) :=
  ⟨fun he => congrArg u (hp.germ he),
    fun hh j => (Cube.Family.constant hu).comp (hp.family hh j)⟩

theorem prodMk (hp : Local p) {v : Background J E → J → E → G} (hv : Local v) :
    Local (fun H j x => (p H j x,v H j x)) :=
  ⟨fun he => Prod.ext (hp.germ he) (hv.germ he),
    fun hh j => (hp.family hh j).prodMk (hv.family hh j)⟩

theorem add (hp : Local p) (hq : Local q) : Local (p+q) :=
  ⟨fun he => congrArg₂ (·+·) (hp.germ he) (hq.germ he),
    fun hh j => (hp.family hh j).add (hq.family hh j)⟩

theorem sub (hp : Local p) (hq : Local q) : Local (p-q) :=
  ⟨fun he => congrArg₂ (·-·) (hp.germ he) (hq.germ he),
    fun hh j => (hp.family hh j).sub (hq.family hh j)⟩

theorem smul (hp : Local p) (c : ℝ) : Local (c • p) :=
  hp.comp (u := fun x => c • x) (contDiff_id.const_smul c)

theorem mul {a b : Background J E → J → E → ℂ} (ha : Local a) (hb : Local b) : Local (a*b) :=
  (ha.prodMk hb).comp (u := fun z => z.1 * z.2) (contDiff_fst.mul contDiff_snd)

theorem sum {ι : Type*} (s : Finset ι) {v : ι → Background J E → J → E → F}
    (hv : ∀ i ∈ s, Local (v i)) : Local (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self _ _)).add (ih fun _ hj => hv _ (Finset.mem_insert_of_mem hj))

theorem germ_nhds (hp : Local p) {H H' : Background J E} {j x}
    (he : H j =ᶠ[𝓝 x] H' j) : p H j =ᶠ[𝓝 x] p H' j := by
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  exact hp.germ hy

theorem derivative (hp : Local p) :
    Local (fun H j => fderiv ℝ (p H j)) := by
  refine ⟨fun he => (hp.germ_nhds he).fderiv_eq,?_⟩
  intro Z Y _ _ _ H hH j
  let v (z : Z) (r : Y × E) := p (H z r.1) j r.2
  have hv : Cube.Family v := hp.family hH j
  let L := ContinuousLinearMap.inr ℝ Y E
  let D (A : (Y × E) →L[ℝ] F) := A.comp L
  have hD : ContDiff ℝ ∞ D := contDiff_id.clm_comp contDiff_const
  have he (z : Z) (r : Y × E) :
      fderiv ℝ (p (H z r.1) j) r.2 = D (fderiv ℝ (v z) r) := by
    have hu : HasFDerivAt (fun x => (r.1,x)) L r.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact (((hv.smooth z).differentiable (by simp) r).hasFDerivAt.comp r.2 hu).fderiv
  simp_rw [he]
  exact (Cube.Family.constant hD).comp hv.derivative

theorem directional {a : Background J E → J → E → ℂ} (ha : Local a) (v : E) :
    Local (fun H => directional (a H) v) :=
  ha.derivative.comp (u := fun A => A v) (contDiff_id.clm_apply contDiff_const)

theorem interaction {a b : Background J E → J → E → ℂ} (ha : Local a) (hb : Local b)
    (k l : E) (i : ℕ) : Local (fun H => interaction i (a H) (b H) k l 0) := by
  induction i generalizing a b with
  | zero =>
    simp only [Toroidal.interaction,convolution_zero]
    exact ha.mul hb
  | succ i ih =>
    simp only [Toroidal.interaction,Pi.add_apply]
    exact (ih (ha.directional ((1/2 : ℝ) • l)) hb).add
      (ih ha (hb.directional (-((1/2 : ℝ) • k))))

theorem term {a b : Background J E → J → E → ℂ} (ha : Local a) (hb : Local b)
    (k l : E) (i : ℕ) : Local (fun H => term (a H) (b H) k l i) :=
  (ha.interaction hb k l i).smul (i.factorial : ℝ)⁻¹

end Local


variable {L : Submodule ℤ E}

def LocalModes (a : Background J E → Modes J E L) : Prop :=
  ∀ k, Local (fun H => mode (a H) k)

namespace LocalModes

variable {a b : Background J E → Modes J E L}

theorem zero : LocalModes (0 : Background J E → Modes J E L) := fun _ => Local.zero

theorem add (ha : LocalModes a) (hb : LocalModes b) : LocalModes (a+b) :=
  fun k => (ha k).add (hb k)

theorem sub (ha : LocalModes a) (hb : LocalModes b) : LocalModes (a-b) :=
  fun k => (ha k).sub (hb k)

theorem smul (ha : LocalModes a) (c : ℝ) : LocalModes (c • a) :=
  fun k => (ha k).smul c

theorem neg (ha : LocalModes a) : LocalModes (-a) := by simpa using ha.smul (-1)

theorem sum {ι : Type*} (s : Finset ι) {v : ι → Background J E → Modes J E L}
    (hv : ∀ i ∈ s, LocalModes (v i)) : LocalModes (fun H => ∑ i ∈ s, v i H) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self _ _)).add (ih fun _ hj => hv _ (Finset.mem_insert_of_mem hj))

theorem single {p : Background J E → J → E → ℂ} (k : L) (hp : Local p) :
    LocalModes (fun H => spike k (p H)) := by
  intro l
  simp only [mode_spike]
  by_cases hl : l = k
  · simp only [ite_eq_left hl]; exact hp
  · simp only [ite_eq_right hl]; exact Local.zero

theorem productTerm (ha : LocalModes a) (hb : LocalModes b) (s t : Finset L) (i : ℕ) :
    LocalModes (fun H => productTerm s t (a H) (b H) i) := by
  unfold Toroidal.productTerm
  refine sum s (v := fun k H => ∑ l ∈ t, spike (k+l)
    (term (mode (a H) k) (mode (b H) l) (k:E) (l:E) i)) fun k _ => ?_
  exact sum t (v := fun l H => spike (k+l)
    (term (mode (a H) k) (mode (b H) l) (k:E) (l:E) i))
    (fun l _ => single _ ((ha k).term (hb l) _ _ _))

end LocalModes

section Inner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {M : Submodule ℤ V} {a : Background J V → Modes J V M}
    {freq : Background J V → J → V → V}

theorem LocalModes.principal (M : Submodule ℤ V) :
    LocalModes (fun H : Background J V => Symbol.principal H M) := by
  intro k
  change Local (fun (H : Background J V) j x => Symbol.principal H M j x k)
  by_cases hk : (k : V) = 0
  · simp only [Symbol.principal,ite_eq_left hk]
    exact (Local.input (E := V) (J := J)).comp Complex.ofRealCLM.contDiff
  · simp only [Symbol.principal,ite_eq_right hk]
    exact Local.zero

theorem Local.divisor (hf : Local freq) (k : V) :
    Local (fun H j x => Symbol.divisor (freq H) j x k) :=
  hf.comp (innerSL ℝ k).contDiff

theorem LocalModes.multiplier (ha : LocalModes a) (hf : Local freq) (δ : ℝ) (τ : ℕ) :
    LocalModes (fun H => Symbol.multiplier (freq H) δ τ (a H)) := by
  intro k
  let solve (p : ℂ × ℝ) := Complex.I * Matching.generator p.1 p.2 (scaled δ τ ‖k‖ p.2)
  have hs : ContDiff ℝ ∞ solve :=
    contDiff_const.mul (smooth_solve contDiff_fst contDiff_snd δ ‖k‖ τ)
  exact ((ha k).prodMk (hf.divisor k)).comp hs

variable [CompleteSpace V]

def frequencies (H : Background J V) (j : J) (x : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (H j) x)

theorem frequencies_inner (H : Background J V) (j : J) (x k : V) :
    inner ℝ k (frequencies H j x) = fderiv ℝ (H j) x k := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

theorem Local.frequencies : Local (frequencies : Background J V → J → V → V) :=
  Local.input.derivative.comp (InnerProductSpace.toDual ℝ V).symm.contDiff

end Inner
end BerryTabor.Toroidal
