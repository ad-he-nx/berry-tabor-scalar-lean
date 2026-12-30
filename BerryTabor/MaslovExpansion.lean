module

public import BerryTabor.MaslovMorse
public import BerryTabor.MaslovFresnel
public import BerryTabor.MaslovOffset
public import BerryTabor.PhaseBridgeStationary

@[expose] public section


/-!
# Cancellation for the mixed stationary integral across caustics

The signature of a transverse Morse chart is computed without a regular
path joining the two endpoint projections. The Gauss-map weights on the
two columns cancel its complex Gaussian phase. The uniform expansion
retains the exact positive density and all orders of the remainder.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Real Stationary Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace ComplexConjugate

variable {d : ℕ} {s t : ℝ} {q p : E d × E d → E d} {a : E d × E d}
    (G : Generator q p a t) (H : Generator q p a s)

theorem generator_map (G : Generator q p a t) : CanonicalAt q p a := by
  have hc := G.target.self_of_nhds.1.2.1
  rwa [G.source.self_of_nhds] at hc

theorem generator_regular (G : Generator q p a t) :
    (angularJac q a + t • angularJac p a).det ≠ 0 := by
  have ht := projection_regular G.target.self_of_nhds.1
  rwa [G.source.self_of_nhds] at ht

theorem generator_frame (G : Generator q p a t) :
    Lagrangian (angularJac q a) (angularJac p a) :=
  angular_lagrangian (ι := Fin d) (generator_map G).2.2

def unitWeight (G : Generator q p a t) (F : ℝ) :=
  weight F (generator_frame G) (generator_regular G)

theorem same_regular_path (G : Generator q p a t) : PhaseBridge.RegularPath q p a t t := by
  intro c _
  have hi := PhaseBridge.mixed_injective G.target.self_of_nhds.1
  rw [G.source.self_of_nhds] at hi
  rw [sub_self, mul_zero, add_zero]
  exact hi

theorem fresnel_at (hs : ContDiff ℝ ∞ H.S) (g : E (d+d) → ℝ) (hg : ContDiff ℝ ∞ g)
    (he : g =ᶠ[𝓝 0] fun y => PhaseBridge.recentered G H (Bilinear.split d) (0,y))
    (c : Morse.Chart g) (F : ℝ) {h : ℝ} (hh : 0 < h) :
    prefactor (width c.q h) =
      (h:ℂ)^d * ((unitWeight G F : ℂ) * conj (unitWeight H F : ℂ)) := by
  by_cases hst : t = s
  · subst s
    rw [PhaseBridge.signature_at G H hs g hg he c (same_regular_path G) h hh,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
    have heq : unitWeight G F = unitWeight H F := rfl
    rw [heq, mul_inv_cancel, Circle.coe_one, mul_one]
  have hw := (signature_near G H hs (sub_ne_zero.mpr hst)).self_of_nhds g hg
    (by simpa only [PhaseBridge.recentered, add_zero] using he) c
  rw [G.source.self_of_nhds] at hw
  have hu : unitWeight G F = unitWeight H F * stationaryPhase (angularJac q a)
      (angularJac p a) s t :=
    stationary_weight F (generator_frame G) (generator_regular H) (generator_regular G)
      (sub_ne_zero.mpr hst)
  rw [fresnel c.q c.signs hh, hw, hu, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
    mul_comm (unitWeight H F), mul_assoc, mul_inv_cancel, mul_one, stationaryPhase,
    Fintype.card_fin]

theorem cancellation (hs : ContDiff ℝ ∞ H.S) (g : E (d+d) → ℝ) (hg : ContDiff ℝ ∞ g)
    (he : g =ᶠ[𝓝 0] fun y => PhaseBridge.recentered G H (Bilinear.split d) (0,y))
    (c : Morse.Chart g) (F : ℝ) {h : ℝ} (hh : 0 < h) :
    conj (unitWeight G F : ℂ) * (unitWeight H F : ℂ) * prefactor (width c.q h) = (h:ℂ)^d := by
  rw [fresnel_at G H hs g hg he c F hh, ← Circle.coe_inv_eq_conj,
    ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.coe_mul,
    mul_left_comm, ← Circle.coe_mul]
  have heq (u v : Circle) : (u⁻¹*v)*(u*v⁻¹) = 1 := by
    calc
      _ = (u⁻¹*u)*(v*v⁻¹) := by ac_rfl
      _ = 1 := by simp
  rw [heq, Circle.coe_one, mul_one]

/-- Every mixed expansion uses the same lifts as the deck corrections.
The statement quantifies over F because the relative ratio does not
depend on the global choice of lifted angle. -/
theorem expansion (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (hs : ContDiff ℝ ∞ H.S) (ha : PhaseBridge.SamePrimitive G H) :
    PhaseBridge.Expansion G H (Bilinear.split d) Z (fun u ρ =>
      ρ^2 * |(PhaseBridge.jac q p t (G.z u)).det| =
        (s*t)^d * |(PhaseBridge.jac q p s (G.z u)).det|)
      (fun σ => ∀ F h : ℝ, 0 < h →
        conj (unitWeight G F : ℂ) * (unitWeight H F : ℂ) *
          prefactor (width σ h) = (h:ℂ)^d) :=
  PhaseBridge.uniform_of_profile G H (Bilinear.split d) Z hs ha _
    (PhaseBridge.density_ratio G H hs) _
    (fun g hg he c F _ hh => cancellation G H hs g hg he c F hh)

end BerryTabor.Canonical.Maslov
