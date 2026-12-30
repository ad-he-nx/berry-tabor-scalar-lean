module

public import BerryTabor.ConcentrationTaylorOperator

@[expose] public section


/-!
# Poisson law for the full smooth h-dependent angular prescription

For a fixed smooth real rule A, the lower symbol at each action x is
h times A evaluated at h, x, the full finite jet of H at x, and the
angle. The operator is on Haar L² of the flat torus. All conclusions
hold simultaneously for all admissible windows and h-dependent offsets.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.SmoothLower

open Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point)
open RapidModes (BoundedLower PhysicalStatistics)

variable {n d k : ℕ}

def Limit (A : SmoothLower d k) (W : Set (Point d)) (H : Batch.FunctionSpace d) :=
  (∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t)) → ∀ a b (V : PhaseWindow volume H.val a b),
    H.val ⁻¹' Icc a b ⊆ W → ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset d,
      PhysicalStatistics V hν (A.physical H θ) ∧
      ∀ R : ℝ → Operator d, (∀ h, IsSelfAdjoint (R h)) →
        Tendsto (fun h => ‖R h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) →
          PhysicalStatistics V hν (fun h => transport (torusUnitary d) (A.withTail H θ R h))

private theorem sum_small {P R : ℝ → Operator d}
    (hp : Tendsto (fun h => ‖P h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hr : Tendsto (fun h => ‖R h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun h => ‖(P + R) h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := hp.add hr
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact div_nonneg (norm_nonneg _) (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [Pi.add_apply,← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem transfer {W : Set (Point d)} (A : SmoothLower d k) (H : Batch.FunctionSpace d)
    (hb : A.Bounds H) (hl : RapidModes.BoundedPhysicalLimit (A.lower H hb) W H.val) :
    A.Limit W H := by
  intro hf a b V hw
  obtain ⟨hν,hs⟩ := hl hf a b V hw
  refine ⟨hν,fun θ => ?_⟩
  let L := A.lower H hb
  let D := A.coupling H θ - L.coupling θ
  have hd : ∀ h, IsSelfAdjoint (D h) := by
    intro h
    change star (A.coupling H θ h - L.coupling θ h) = _
    erw [star_sub,show star (A.coupling H θ h) = _ from A.coupling_sa H hb θ h,
      show star (L.coupling θ h) = _ from L.coupling_sa θ h]
    rfl
  have he (h : ℝ) : L.coupling θ h + D h = A.coupling H θ h := by
    change L.coupling θ h + (A.coupling H θ h - L.coupling θ h) = _
    exact add_sub_cancel _ _
  have hn : Tendsto (fun h => ‖D h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) := A.negligible H hb θ
  constructor
  · have eq : A.physical H θ =
        fun h => transport (torusUnitary d) (L.withTail H.val θ D h) := by
      funext h
      rw [physical,full,BoundedLower.withTail,he]
    rw [eq]
    exact (hs θ).2 D hd hn
  · intro R hr hm
    have eq (h : ℝ) : A.withTail H θ R h = L.withTail H.val θ (D+R) h := by
      rw [withTail,BoundedLower.withTail,Pi.add_apply,← add_assoc,he]
    simp only [eq]
    refine (hs θ).2 (D+R) ?_ (sum_small hn hm)
    intro h
    change star (D h + R h) = _
    erw [star_add,show star (D h) = _ from hd h,show star (R h) = _ from hr h]
    rfl

theorem prevalent {W : Set (Point (n+2))} (A : SmoothLower (n+2) k) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧ (A.Bounds H → A.Limit W H)) := by
  obtain ⟨D,hD,hp,hk⟩ := A.polynomial.bounded_poisson hW
  exact ⟨D,hD,fun H hH => ⟨(hp H hH).1,
    fun hb => A.transfer H hb ((hp H hH).2 (A.polynomial_bounds H hb))⟩,hk⟩

/-- Explicit spectral conclusion for a real-valued smooth h-dependent angular
prescription. For additional self-adjoint o(h^d) tails see `prevalent`. -/
theorem poisson {W : Set (Point (n+2))} (A : SmoothLower (n+2) k) (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧
      (A.Bounds H → (∀ t, Bornology.IsBounded (H.val ⁻¹' Iic t)) → ∀ a b
        (V : PhaseWindow volume H.val a b), H.val ⁻¹' Icc a b ⊆ W →
        ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset (n+2),
          (∀ h, IsSelfAdjoint (A.physical H θ h)) ∧
          (∀ h, h ≠ 0 → Nonempty (DiscreteBasis (A.physical H θ h))) ∧
          (∃ X : ℝ → Spectrum, ∀ h, h ≠ 0 →
            Enumerates (A.physical H θ h) (Icc a b) (X h)) ∧

          ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0,
            Enumerates (A.physical H θ h) (Icc a b) (Y h)) →
            Tendsto (fun h => V.absoluteLaw hν (Y h) (h^(n+2)))
              (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))) := by
  obtain ⟨D,hD,he,hk⟩ := A.prevalent hW
  refine ⟨D,hD,fun H hH => ⟨(he H hH).1,?_⟩,hk⟩
  intro hb hf a b V hw
  obtain ⟨hν,hl⟩ := (he H hH).2 hb hf a b V hw
  exact ⟨hν,fun θ => (hl θ).1⟩

end BerryTabor.Toroidal.Angular.SmoothLower
