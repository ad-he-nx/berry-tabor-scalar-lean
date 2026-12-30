module

public import BerryTabor.ChangeSignaturePhase

@[expose] public section


/-!
# Local constancy of the relative phase across caustics

A single parameter-dependent Morse chart supplies the same signature in
an open neighborhood. The two projection indices need not be separately
locally constant.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology Stationary
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p Q P : V × V → V} {s t : ℝ} {a : V × V} {F : V → V}
    (G : Generator q p a t) (H : Generator Q P a s)

theorem change_near (hf : Change q p Q P a F) : ∀ᶠ b in 𝓝 a, Change q p Q P b F := by
  filter_upwards [eventually_eventually_nhds.mpr hf.regular,
    eventually_eventually_nhds.mpr hf.lifted] with b hb hc
  exact ⟨hf.smooth,hb,hc⟩

theorem recenter_near :
    ∀ᶠ b in 𝓝 a, ∃ L : Generator q p b t, L.z = G.z ∧ L.S = G.S := by
  have hp := ((canonical G).derivative t).continuousAt
  filter_upwards [eventually_eventually_nhds.mpr G.source,
    hp.eventually (eventually_eventually_nhds.mpr G.target)] with b hb hc
  exact ⟨⟨G.pos,G.z,G.S,hb,hc⟩,rfl,rfl⟩

variable [FiniteDimensional ℝ V] {m : ℕ} (e : E m ≃L[ℝ] (V × V))

include G e
theorem index_near (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S) :
    ∀ᶠ b in 𝓝 a, projectionIndex q p t b - projectionIndex Q P s b =
      projectionIndex q p t a - projectionIndex Q P s a := by
  obtain ⟨g,hg,he,hc,D,hD⟩ := extended G H F e hf hs
  obtain ⟨c⟩ := Morse.joint_exists D hg hc hD
  have hh := germ_slice G H F e he
  have h₀ := chart_comparison G H e hf hs (Morse.smooth_slice hg 0)
    hh.self_of_nhds (c.chart c.base_zero)
  let u := project q p t a
  let v (b : V × V) := project q p t b - u
  have hv : Tendsto v (𝓝 a) (𝓝 0) := by
    have hu := (((canonical G).derivative t).continuousAt.sub (continuousAt_const (y := u))).tendsto
    simpa [v,u,Pi.sub_def] using hu
  filter_upwards [recenter_near G,recenter_near H,change_near hf,
    hv.eventually (c.base_open.eventually_mem c.base_zero),hv.eventually hh] with b hL hR hb hB hE
  obtain ⟨L,hL,_⟩ := hL
  obtain ⟨R,_,hR⟩ := hR
  have hR' : ContDiff ℝ ∞ R.S := hR.symm ▸ hs
  have he' : Morse.slice g (v b) =ᶠ[𝓝 0] fun y => recentered L R F e (0,y) := by
    have hi : project q p t a + v b = project q p t b := by unfold v u; abel
    simpa only [recentered,hi,add_zero,hL,hR] using! hE
  have hh' := chart_comparison L R e hb hR' (Morse.smooth_slice hg _) he' (c.chart hB)
  exact hh'.symm.trans h₀

theorem phase_near (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S) :
    ∀ᶠ b in 𝓝 a, (phaseAt q p t b)⁻¹ * phaseAt Q P s b =
      (phaseAt q p t a)⁻¹ * phaseAt Q P s a := by
  filter_upwards [index_near G H e hf hs] with b hb
  simp only [phaseAt,← Circle.exp_neg,← Circle.exp_add]
  congr 1
  linear_combination -(Real.pi/4) * hb

end BerryTabor.Canonical.Transport.Inertia
