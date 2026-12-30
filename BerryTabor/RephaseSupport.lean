module

public import BerryTabor.RephaseSite

@[expose] public section


/-! # Local support conditions for the two orders of integration -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
open PhaseBridge (Parameter)

variable {d : ℕ} {φ : Point d → ℝ} {q p Q P : E d × E d → E d}
    {s t : ℝ} {a : E d × E d} {F : E d → E d} {A : Input d → ℂ}
    {k : ℝ × E d → ℂ} {χ : E d → ℂ} {b : Parameter d ℝ → ℂ}

def enc (y : E d × E d) (r : E d × Input d) : Parameter d ℝ × E d × E d :=
  (((r.1,r.2.2.2.2) - y,r.2.1),r.2.2.1,r.2.2.2.1)

def unpack (y : E d × E d) (r : Parameter d ℝ × E d × E d) : E d × Input d :=
  ((y+r.1.1).1,r.1.2,r.2.1,r.2.2,(y+r.1.1).2)

def packed (y : E d × E d) (χ : E d → ℂ) (A : Input d → ℂ)
    (r : Parameter d ℝ × E d × E d) := χ (unpack y r).1 * A (unpack y r).2

def keyed (y : E d × E d) (u : Input d) : Parameter d ℝ := (u.2.2 - y,u.1)
def output (y : E d × E d) (u : (ℝ × E d) × Parameter d ℝ) : Input d :=
  (u.1.1,u.1.2,y+u.2.1)

def expand (y : E d × E d) (c : ℂ) (k : ℝ × E d → ℂ) (b : Parameter d ℝ → ℂ)
    (u : Input d) := k (u.1,u.2.1) * c * b (keyed y u)

variable (y : E d × E d)

theorem enc_continuous : Continuous (enc y) := by unfold enc; fun_prop

theorem packed_smooth (hχ : ContDiff ℝ ∞ χ) (ha : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (packed y χ A) := by unfold packed unpack; fun_prop

theorem packed_supported :
    tsupport (packed y χ A) ⊆ enc y '' (tsupport χ ×ˢ tsupport A) := by
  have hc : Continuous (unpack y) := by unfold unpack; fun_prop
  have he : tsupport (packed y χ A) ⊆ unpack y ⁻¹' (tsupport χ ×ˢ tsupport A) := by
    refine closure_minimal ?_ (((isClosed_tsupport χ).prod (isClosed_tsupport A)).preimage hc)
    exact fun _ h => ⟨subset_closure (left_ne_zero_of_mul h),subset_closure (right_ne_zero_of_mul h)⟩
  intro r hr
  refine ⟨unpack y r,he hr,?_⟩
  simp [enc,unpack,Prod.ext_iff]

theorem pack_neighborhood {D : Set (Parameter d ℝ × E d × E d)} (hy : y.2 = a.2)
    (hd : D ∈ 𝓝 ((0 : Parameter d ℝ),center q Q P s a)) :
    ∃ U ∈ 𝓝 y.1, ∃ V ∈ 𝓝 (sourcePoint q Q P s a),
      ∀ χ : E d → ℂ, tsupport χ ⊆ U → ∀ A : Input d → ℂ, tsupport A ⊆ V →
        tsupport (packed y χ A) ⊆ D := by
  have he : enc y (y.1,sourcePoint q Q P s a) = (0,center q Q P s a) := by
    simp [enc,sourcePoint,center,project,Prod.ext_iff,hy]
  rw [← he] at hd
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp ((enc_continuous y).continuousAt hd)
  refine ⟨U,hU,V,hV,fun χ hχ A ha => (packed_supported y).trans ?_⟩
  exact image_subset_iff.mpr ((prod_mono hχ ha).trans h)

theorem expand_smooth (c : ℂ) (hk : ContDiff ℝ ∞ k) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (expand y c k b) := by unfold expand keyed; fun_prop

theorem output_continuous : Continuous (output y) := by unfold output; fun_prop

theorem expand_supported (c : ℂ) :
    tsupport (expand y c k b) ⊆ output y '' (tsupport k ×ˢ tsupport b) := by
  let f (u : Input d) := ((u.1,u.2.1),keyed y u)
  have hc : Continuous f := by unfold f keyed; fun_prop
  have he : tsupport (expand y c k b) ⊆ f ⁻¹' (tsupport k ×ˢ tsupport b) := by
    refine closure_minimal ?_ (((isClosed_tsupport k).prod (isClosed_tsupport b)).preimage hc)
    intro u hu
    exact ⟨subset_closure (left_ne_zero_of_mul (left_ne_zero_of_mul hu)),
      subset_closure (right_ne_zero_of_mul hu)⟩
  intro r hr
  refine ⟨f r,he hr,?_⟩
  simp [output,f,keyed]

theorem expand_compact (c : ℂ) (hk : HasCompactSupport k) (hb : HasCompactSupport b) :
    HasCompactSupport (expand y c k b) :=
  ((hk.prod hb).image (output_continuous y)).of_isClosed_subset
    (isClosed_tsupport _) (expand_supported y c)

theorem expand_neighborhood {x : E d} {L : Set (Input d)} (hl : L ∈ 𝓝 (0,x,y)) :
    ∃ K ∈ 𝓝 ((0:ℝ),x), ∃ V ∈ 𝓝 (0 : Parameter d ℝ),
      ∀ (c : ℂ) (k : ℝ × E d → ℂ), tsupport k ⊆ K → ∀ b : Parameter d ℝ → ℂ,
        tsupport b ⊆ V → tsupport (expand y c k b) ⊆ L := by
  have he : output y ((0,x),0) = (0,x,y) := by simp [output]
  rw [← he] at hl
  obtain ⟨K,hK,V,hV,h⟩ := mem_nhds_prod_iff.mp ((output_continuous y).continuousAt hl)
  refine ⟨K,hK,V,hV,fun c k hk b hb => (expand_supported y c).trans ?_⟩
  exact image_subset_iff.mpr ((prod_mono hk hb).trans h)

end BerryTabor.Canonical.Transport.Rephase
