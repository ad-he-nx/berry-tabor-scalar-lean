module

public import BerryTabor.PlaneSynthesis

@[expose] public section


/-! # Spatially supported amplitudes and the two independent cutoffs -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d : ℕ} {a : Left.Data d → ℂ}

structure Cut (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  val : V → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val

theorem cut_exists {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K O : Set V} (hK : IsCompact K) (hO : IsOpen O) (ho : K ⊆ O) :
    ∃ c : Cut V, tsupport c.val ⊆ O ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, c.val y = 1 := by
  obtain ⟨W,hw,hkw,hwo,hc⟩ := exists_open_between_and_isCompact_closure hK hO ho
  obtain ⟨V,hv,hkv,hvw,hv'⟩ := exists_open_between_and_isCompact_closure hK hw hkw
  obtain ⟨f,hf,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hw hv'.isClosed hvw
  have ht : tsupport f = closure W := congrArg closure hs
  refine ⟨⟨f,hf,show IsCompact (tsupport f) from ht.symm ▸ hc⟩,by change tsupport f ⊆ O; rw [ht]; exact hwo,?_⟩
  intro x hx
  filter_upwards [hv.mem_nhds (hkv hx)] with y hy
  exact (he y).mp (subset_closure hy)

structure Spatial (d : ℕ) where
  val : Left.Data d → ℂ
  smooth : ContDiff ℝ ∞ val
  foot : ∃ K : Set (E d), IsCompact K ∧ ∀ h x ξ, val (h,x,ξ) ≠ 0 → x ∈ K

def bump (ρ : Cut (E d)) : Spatial d where
  val z := ρ.val z.2.1
  smooth := Complex.ofRealCLM.contDiff.comp (ρ.smooth.comp (contDiff_fst.comp contDiff_snd))
  foot := ⟨_,ρ.compact,fun _ x _ hx => subset_closure (show ρ.val x ≠ 0 by simpa using hx)⟩

namespace Spatial
variable (A : Spatial d) (χ : Cut ℝ) (τ : Cut (E d))

def cut (z : Left.Data d) : ℂ := ((χ.val z.1 * τ.val z.2.2 : ℝ) : ℂ) * A.val z

theorem smooth_cut : ContDiff ℝ ∞ (A.cut χ τ) :=
  (Complex.ofRealCLM.contDiff.comp
    ((χ.smooth.comp contDiff_fst).mul (τ.smooth.comp (contDiff_snd.comp contDiff_snd)))).mul
    A.smooth

theorem compact_cut : HasCompactSupport (A.cut χ τ) := by
  obtain ⟨K,hK,hs⟩ := A.foot
  refine HasCompactSupport.of_support_subset_isCompact (χ.compact.prod (hK.prod τ.compact)) ?_
  rintro ⟨h,x,ξ⟩ hx
  have hx' : χ.val h * τ.val ξ ≠ 0 :=
    (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hx))
  exact ⟨subset_closure (left_ne_zero_of_mul hx'),hs _ _ _ (right_ne_zero_of_mul hx),
    subset_closure (right_ne_zero_of_mul hx')⟩

def modulated (h : ℝ) (s x : E d) := profile A.val h (s,x)

theorem mem (h : ℝ) (s : E d) : MemLp (A.modulated h s) 2 volume := by
  apply ((smooth_profile A.smooth h).continuous.comp
    (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
  obtain ⟨K,hK,hs⟩ := A.foot
  exact HasCompactSupport.of_support_subset_isCompact hK (fun x hx =>
    hs h x (h • s) (left_ne_zero_of_mul hx))

def packet (h : ℝ) (s : E d) : PhysicalSpace d := (A.mem h s).toLp _

theorem cut_vector {h : ℝ} (hh : 0 < h) (s : E d) :
    vector (A.smooth_cut χ τ) (A.compact_cut χ τ) hh s =
      ((χ.val h * τ.val (h • s) : ℝ) : ℂ) • A.packet h s := by
  apply Lp.ext
  filter_upwards [vector_ae (A.smooth_cut χ τ) (A.compact_cut χ τ) hh s,
    Lp.coeFn_smul ((χ.val h * τ.val (h • s) : ℝ) : ℂ) (A.packet h s),
    (A.mem h s).coeFn_toLp] with x hx hy hz
  rw [hx,hy,Pi.smul_apply,packet,hz,smul_eq_mul]
  exact mul_assoc _ _ _

end Spatial
end BerryTabor.Canonical.Transport.Plane
