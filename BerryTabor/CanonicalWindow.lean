module

public import BerryTabor.CanonicalPairSupport

@[expose] public section


/-! # Exact angular transform of the local graph pairing -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} (F : Patch q p r t)

def focus (q p : E m × E m → E m) (t : ℝ) (r : E m × E m) : Input m :=
  (0,q r,project q p t r)

structure Window (F : Patch q p r t) where
  chart : Fiber.Chart (averageAngle F.S)
  U : Set (Input m)
  near : U ∈ 𝓝 (focus q p t r)
  inside : ∀ u ∈ U, u.2.2 ∈ F.D
  common : U ×ˢ U ⊆ joinPair ⁻¹' chart.domain

theorem Patch.window : Nonempty (Window F) := by
  obtain ⟨C,hC⟩ := angle_chart F.smooth F.target
  let x := focus q p t r
  have hn : joinPair ⁻¹' C.domain ∈ 𝓝 (x,x) :=
    (show Continuous (joinPair (m := m)) by unfold joinPair; fun_prop).continuousAt
      (C.domain_open.mem_nhds hC)
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp hn
  have hd : {u : Input m | u.2.2 ∈ F.D} ∈ 𝓝 x :=
    continuous_snd.snd.continuousAt (F.opened.mem_nhds F.center)
  refine ⟨C,U ∩ V ∩ {u | u.2.2 ∈ F.D},inter_mem (inter_mem hU hV) hd,
    fun _ hu => hu.2,?_⟩
  exact fun _ hu => h ⟨hu.1.1.1,hu.2.1.2⟩

end BerryTabor.Canonical
