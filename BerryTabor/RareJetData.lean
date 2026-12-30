module

public import BerryTabor.RareCorrection
public import BerryTabor.JetExposure

@[expose] public section


/-!
# Exact identification of the lower-symbol exposure

Once the probes are split into the background and active coefficients,
the exposed model agrees label by label with the corrected tiling.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Jet
open Probe Rare.Box
open Rare.Box.UnitGrid (Q lo side)
open Cube (proposed redraw Choices)
open Cube.Varying (State)

theorem eq_of_level (M : Rare.Model)
    (level : ∀ q, M.I → M.U q → ℝ)
    (hm : ∀ q i, Measurable (level q i)) (he : level = M.level) :
    { M with level := level, measurable := hm } = M := by
  subst level
  rfl

variable {n : ℕ}

def data (T : Rule (n+2)) (H : Point (n+2) → ℝ) (N : ℕ)
    (hH : ContDiff ℝ ∞ H) (ξ : Draw (n+2)) (G : Principal (n+2) (State (n+2)))
    (he : G.F =ᶠ[𝓝 (ξ,Cube.Varying.clip 0)] adjusted T H N)
    (D : ℝ) (_hD : 0 ≤ D)
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ q : Q (n+2) h, Bounds (Rq T H N ξ h q) D)
    (hl : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ q : Q (n+2) h, ∀ x ∈ core (lo q) (side h),
      ∀ v : Choices (n+2) h, T.symbol (proposed H N (redraw h ξ v)) h x =
        level T H N ξ h q x (v q))
    (s : ℝ → Shift (n+2)) :
    FullFamily (fun h => model T H N hH ξ h (s h)) (G.profile (ξ,Cube.Varying.clip 0)) n := by
  refine family T H N ξ G D he hb hl s _ ?_
  intro h t ht hf
  let M := model T H N hH ξ h (s h)
  refine eq_of_level (tiling T H N ξ G D t ht (s h)).model M.level M.measurable ?_
  funext q i v
  exact (model_level T H N hH ξ (s h) q i v).trans
    (tiling_model_level T H N ξ G D t ht (s h) hf q i v).symm

theorem data_of_increasing (T : Rule (n+2)) (H : Point (n+2) → ℝ) (N : ℕ)
    (hH : ContDiff ℝ ∞ H) (ξ : Draw (n+2)) (hp : Cube.Increasing (proposed H N ξ))
    (D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ q : Q (n+2) h, Bounds (Rq T H N ξ h q) D)
    (hl : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ q : Q (n+2) h, ∀ x ∈ core (lo q) (side h),
      ∀ v : Choices (n+2) h, T.symbol (proposed H N (redraw h ξ v)) h x =
        level T H N ξ h q x (v q)) :
    ∃ r : Profile, (volume.restrict (core 0 1)).map (proposed H N ξ) =
      volume.withDensity (fun x => ENNReal.ofReal (r.r x)) ∧
      ∀ s : ℝ → Shift (n+2),
        Nonempty (FullFamily (fun h => model T H N hH ξ h (s h)) r n) := by
  have ha := adjusted_family T N hH
  obtain ⟨G,he⟩ := Cube.local_principal ha.smooth ha.joint
    (show Cube.Increasing (adjusted T H N (ξ,Cube.Varying.clip 0)) by
      rw [adjusted_zero]; exact hp)
  refine ⟨G.profile (ξ,Cube.Varying.clip 0), ?_,
    fun s => ⟨data T H N hH ξ G he D hD hb hl s⟩⟩
  rw [← adjusted_zero T H N ξ, ← he.eq_of_nhds]
  exact G.target _

end BerryTabor.Jet
