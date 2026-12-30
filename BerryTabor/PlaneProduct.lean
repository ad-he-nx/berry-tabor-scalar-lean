module

public import BerryTabor.PlaneGraph
public import BerryTabor.PlaneScale

@[expose] public section


/-!
# Compact products from a graph identity on elementary plane waves

The hypothesis is a full-symbol test, with no superposition of
frequencies, packet remainder estimate, or L² operator bound in it.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d : ℕ} {a : Left.Data d → ℂ}

variable {X M : Type} [MeasurableSpace M] {m : Measure M}
    {U : Source m d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {N : ℕ}

structure Test (U : Source m d X) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (N : ℕ) where
  a : Left.Data d → ℂ
  b : Left.Data d → ℂ
  ha : ContDiff ℝ ∞ a
  hb : ContDiff ℝ ∞ b
  ka : HasCompactSupport a
  kb : HasCompactSupport b
  point : ∃ k : E d → ℝ, Continuous k ∧ HasCompactSupport k ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h,
      ∃ r : E d → Lp ℂ 2 m, Continuous r ∧ HasCompactSupport r ∧
        (∀ ξ, ‖r ξ‖ ≤ h^(N+d) * ‖k ξ‖) ∧
        ∀ s, (U.insert (vector ha ka hh s),
          U.insert (vector hb kb hh s) + r (h • s)) ∈ (P h).graph

def Test.product (A : Test U P N)
    (hc : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsClosed) : ProductRule U P N where
  a := A.a
  b := A.b
  smooth_a := A.ha
  smooth_b := A.hb
  compact_a := A.ka
  compact_b := A.kb
  action := by
    obtain ⟨k,hk,kk,hp⟩ := A.point
    have hk2 : MemLp k 2 volume := hk.memLp_of_hasCompactSupport kk
    refine ⟨‖hk2.toLp k‖,norm_nonneg _,?_⟩
    filter_upwards [hp,hc,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with h ht hclosed hh hl
    have hh' : 0 < h := hh
    have hl' : h < 1 := hl
    obtain ⟨r,hr,kr,hb,he⟩ := ht hh'
    have h2 := scaled_mem hr kr hh'
    refine ⟨residual h2,(residual_norm h2).trans (scaled_bound hr kr hk kk hh' hl'.le hb),?_⟩
    intro u v w hd hu hu2 hv hw hev hew
    let t := hu.toSchwartzMap hd
    have heq : hu2.toLp u = t.toLp 2 := by
      exact Lp.ext (hu2.coeFn_toLp.trans (t.coeFn_toLp (p := 2) (by norm_num)).symm)
    rw [heq]
    exact graph_action A.ha A.ka A.hb A.kb hh' hclosed U.insert h2
      (hr.comp (show Continuous (fun x : E d => h • x) by fun_prop)) he t hv hw hev hew

end BerryTabor.Canonical.Transport.Plane
