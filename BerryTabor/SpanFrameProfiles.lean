module

public import BerryTabor.SpanFramePackets

@[expose] public section


/-!
# Principal packet lifts from translated Fourier profiles

The candidate for matching a packet is explicit. Shift the Fourier
coordinates of its leading angular profile to the moving input, then
apply an ordinary action cutoff. The Gram expansion verifies its leading
profile by testing one outgoing frequency at a time.
-/
open Set Filter Topology MeasureTheory
noncomputable section
namespace BerryTabor.Polar
open IntegralActions Symbol Toroidal
open RapidModes (TestCut)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {d N : ℕ} {D : Set (Space d)} {θ : Offset d}
    {A L : Map (State d) Y} {p : Series d} {n : ℝ → lattice d}

def shiftedProfile (θ : Offset d) (n : ℝ → lattice d) (b : TestCut D)
    (u : State d) (h : ℝ) : State d :=
  b.A θ h (Weighted.permute (Equiv.prodCongr (Equiv.refl Unit)
    (Equiv.subRight (n h))) u)

theorem shifted_bounded (θ : Offset d) (n : ℝ → lattice d) (b : TestCut D) (u : State d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖shiftedProfile θ n b u h‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := b.bound θ
  refine ⟨B*‖u‖,by positivity,?_⟩
  filter_upwards [hb] with h hh
  rw [pow_zero,mul_one] at hh
  unfold shiftedProfile
  refine ((b.A θ h).le_opNorm _).trans ?_
  rw [Weighted.norm_permute]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

structure ProfileTest (D : Set (Space d)) (θ : Offset d) (A : Map (State d) Y)
    (x : Space d) (n : ℝ → lattice d) where
  near : Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x)
  b : TestCut D
  one : b.χ =ᶠ[𝓝 x] 1
  packets : Set (ℝ → Y)
  profile : (ℝ → Y) → State d
  bounded : ∀ T ∈ packets, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖T h‖ ≤ C
  read : ∀ T ∈ packets, ∀ k : lattice d,
    Tendsto (fun h => inner ℂ (A h (e () (n h + k))) (T h)) (𝓝[>] 0) (𝓝 (profile T ((),k)))
  lift : ∀ T ∈ packets, (fun h => A h (shiftedProfile θ n b (profile T) h)) ∈ packets
  divide : ∀ U ∈ packets, ∀ V ∈ packets, profile U = profile V →
    ∃ R ∈ packets, ∀ᶠ h : ℝ in 𝓝[>] 0, U h - V h = h • R h

variable [CompleteSpace Y] {x : Space d}

theorem ProfileTest.shift_limit (C : ProfileTest D θ A x n) (hN : 0 < N)
    (hp : RapidModes.Represents θ N (pair A A) p) (hu : UnitOn p D)
    (u : State d) (k : lattice d) :
    Tendsto (fun h => inner ℂ (A h (e () (n h + k)))
      (A h (shiftedProfile θ n C.b u h))) (𝓝[>] 0) (𝓝 (u ((),k))) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx : Tendsto (fun h => h • (((n h+k : lattice d) : Space d) + θ h ()))
      (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have hh := C.near.add (ht.smul (tendsto_const_nhds (x := (k : Space d))))
    simp only [zero_smul,add_zero] at hh
    refine hh.congr' (.of_forall fun h => ?_)
    simp only [mid,Submodule.coe_zero,Submodule.coe_add,smul_zero,add_zero,smul_add]
    abel
  have hb := hx.eventually C.one
  obtain ⟨B,hB,hg⟩ := leading_cut hN hp hu C.b
  obtain ⟨R,hR,hr⟩ := shifted_bounded θ n C.b u
  let f (h : ℝ) := inner ℂ (A h (e () (n h + k))) (A h (shiftedProfile θ n C.b u h))
  have hz : Tendsto (fun h => u ((),k) - f h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hl : Tendsto (fun h => B*h*R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (ht.const_mul B).mul_const R
    apply squeeze_zero_norm' _ hl
    filter_upwards [hb,hg,hr] with h hb hg hr
    change C.b.χ _ = 1 at hb
    let v := e () (n h+k)
    have he : C.b.A θ h v = v := by
      rw [show v = e () (n h+k) from rfl,C.b.on_mode,hb,Complex.ofReal_one,one_smul]
    have hv : inner ℂ v (shiftedProfile θ n C.b u h) = u ((),k) := by
      rw [shiftedProfile,← ContinuousLinearMap.adjoint_inner_left,C.b.selfAdjoint,he]
      rw [show v = e () (n h+k) from rfl,inner_e]
      change u ((),n h + k - n h) = _
      rw [add_sub_cancel_left]
    have hd := application hg v
    rw [Pi.mul_apply,mul_apply_eq_comp,he,Pi.sub_apply,sub_apply,Pi.one_apply,one_apply_eq_self,
      show ‖v‖ = 1 from e_norm _ _,mul_one,pow_one] at hd
    unfold f
    rw [← hv,← ContinuousLinearMap.adjoint_inner_left (A h),← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hd hr (norm_nonneg _)
      ((norm_nonneg _).trans hd))
  simpa using (tendsto_const_nhds (x := u ((),k))).sub hz

def ProfileTest.principal (C : ProfileTest D θ A x n) (hN : 0 < N)
    (hp : RapidModes.Represents θ N (pair A A) p) (hu : UnitOn p D)
    (ho : IsOpen D) : PrincipalPackets D θ A where
  packets := C.packets
  symbol := C.profile
  bounded := C.bounded
  divide := C.divide
  leading T ht := by
    obtain ⟨b,hb,_⟩ := C.b.enclose C.b ho
    obtain ⟨B,hB,hr⟩ := shifted_bounded θ n C.b (C.profile T)
    refine ⟨b,shiftedProfile θ n C.b (C.profile T),⟨B,hB,?_⟩,C.lift T ht,?_⟩
    · filter_upwards [hr] with h hh
      refine ⟨hh,?_⟩
      rw [shiftedProfile,← ContinuousLinearMap.comp_apply,b.absorb C.b θ hb]
    apply lp.ext
    funext j
    rcases j with ⟨_,k⟩
    exact tendsto_nhds_unique (C.shift_limit hN hp hu (C.profile T) k)
      (C.read _ (C.lift T ht) k)

theorem span_of_profiles (ho : IsOpen D) (hN : 0 < N)
    (hp : RapidModes.Represents θ N (pair A A) p) (hu : UnitOn p D)
    (h : ∀ x ∈ D, ∃ (n : ℝ → lattice d) (C : ProfileTest D θ A x n),
      (fun t => L t (e () (n t))) ∈ C.packets) :
    PrincipalSpan D θ A L := by
  intro x hx
  obtain ⟨n,C,hc⟩ := h x hx
  exact ⟨n,C.near,C.principal hN hp hu ho,hc⟩

end BerryTabor.Polar
