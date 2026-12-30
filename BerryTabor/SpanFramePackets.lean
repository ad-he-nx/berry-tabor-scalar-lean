module

public import BerryTabor.SpanFrame

@[expose] public section


/-!
# Principal symbols of individual moving packets

The only spanning operation is at order zero. Equal principal symbols
allow division of their difference by h within the packet class. Different
classes, moving columns and collars may be used at different actions.
-/
open Set Filter Topology MeasureTheory
noncomputable section
namespace BerryTabor.Polar
open IntegralActions Symbol Toroidal
open RapidModes (TestCut)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {d : ℕ} {D : Set (Space d)} {θ : Offset d}
    {A L : Map (State d) Y}

structure PrincipalPackets (D : Set (Space d)) (θ : Offset d) (A : Map (State d) Y) where
  packets : Set (ℝ → Y)
  symbol : (ℝ → Y) → State d
  bounded : ∀ T ∈ packets, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖T h‖ ≤ C
  divide : ∀ U ∈ packets, ∀ V ∈ packets, symbol U = symbol V →
    ∃ R ∈ packets, ∀ᶠ h : ℝ in 𝓝[>] 0, U h - V h = h • R h
  leading : ∀ T ∈ packets, ∃ (b : TestCut D) (v : ℝ → State d),
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖v h‖ ≤ C ∧ b.A θ h (v h) = v h) ∧
    (fun h => A h (v h)) ∈ packets ∧ symbol T = symbol (fun h => A h (v h))

theorem PrincipalPackets.approximate (C : PrincipalPackets D θ A) (ho : IsOpen D)
    {T : ℝ → Y} (ht : T ∈ C.packets) (m : ℕ) :
    ∃ (b : TestCut D) (v : ℝ → State d) (B : ℝ), 0 ≤ B ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ‖v h‖ ≤ B ∧ b.A θ h (v h) = v h ∧
      ‖T h - A h (v h)‖ ≤ B*h^m := by
  induction m generalizing T with
  | zero =>
    obtain ⟨B,hB,hb⟩ := C.bounded T ht
    obtain ⟨b,_⟩ := C.leading T ht
    refine ⟨b,0,B,hB,?_⟩
    filter_upwards [hb] with h hh
    simp [hh,hB]
  | succ m ih =>
    obtain ⟨b,v,⟨B,hB,hb⟩,hv,he⟩ := C.leading T ht
    obtain ⟨R,hR,hr⟩ := C.divide T ht _ hv he
    obtain ⟨c,w,W,hW,hw⟩ := ih hR
    obtain ⟨a,ha,ha'⟩ := b.enclose c ho
    refine ⟨a,fun h => v h + h • w h,B+W,add_nonneg hB hW,?_⟩
    filter_upwards [hb,hr,hw,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with h hv hr hw (hp : 0 < h) (hl : h < 1)
    have hab : a.A θ h (v h) = v h := by
      conv_lhs => arg 2; rw [← hv.2]
      rw [← ContinuousLinearMap.comp_apply,a.absorb b θ ha,hv.2]
    have hac : a.A θ h (w h) = w h := by
      conv_lhs => arg 2; rw [← hw.2.1]
      rw [← ContinuousLinearMap.comp_apply,a.absorb c θ ha',hw.2.1]
    refine ⟨(norm_add_le _ _).trans (add_le_add hv.1 ?_),?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg hp.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hl.le).trans hw.1
    · rw [map_add,RCLike.real_smul_eq_coe_smul (K := ℂ) h (w h),map_smul,
         hab,hac]
    · rw [map_add,RCLike.real_smul_eq_coe_smul (K := ℂ) h (w h),map_smul,
        ← RCLike.real_smul_eq_coe_smul,← sub_sub,hr,← smul_sub,norm_smul,
        Real.norm_of_nonneg hp.le,pow_succ',mul_left_comm (B+W)]
      exact mul_le_mul_of_nonneg_left (hw.2.2.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (by positivity))) hp.le

def PrincipalSpan (D : Set (Space d)) (θ : Offset d) (A L : Map (State d) Y) : Prop :=
  ∀ x ∈ D, ∃ n : ℝ → lattice d, Tendsto (fun h => mid θ h 0 () (n h)) (𝓝[>] 0) (𝓝 x) ∧
    ∃ C : PrincipalPackets D θ A, (fun h => L h (e () (n h))) ∈ C.packets

theorem PrincipalSpan.sample (h : PrincipalSpan D θ A L) (ho : IsOpen D) (m : ℕ) :
    SampleSpan m D θ A L := by
  intro x hx
  obtain ⟨n,hn,C,hc⟩ := h x hx
  obtain ⟨b,v,B,hB,hv⟩ := C.approximate ho hc m
  refine ⟨n,hn,b,v,B,hB,?_⟩
  filter_upwards [hv] with t ht
  rw [ht.2.1]
  exact ⟨ht.1,ht.2.2⟩

end BerryTabor.Polar
