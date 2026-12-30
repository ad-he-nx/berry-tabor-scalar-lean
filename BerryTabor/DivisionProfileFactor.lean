module

public import BerryTabor.DivisionProbe
public import BerryTabor.DivisionProfile

@[expose] public section


/-! # A compact angular factor representing a packet at a chosen action -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport Transport.Rephase Angular
open scoped ContDiff
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
variable {M X : Type} [MeasurableSpace M] {m : Measure M}
    {J : Type} [Fintype J] {B : Cross.Partition m J d X}
    {tube : Set (E d) → Set X} (A : Sources C B tube)

namespace Site

variable (L : Site c S) (a : L.W.Column)

theorem enlarge_column :
    ∃ (R : Site c S) (b : R.W.Column), R.W.Room b ∧
      (∀ h I, inserted A L a h I = inserted A R b h I) ∧
      ∀ g, L.Profile a g → R.Profile b g := by
  obtain ⟨V,hV⟩ := L.W.expand_compact a.compact a.inside
  let R : Site c S := ⟨L.chart,L.narrow,V⟩
  let b : R.W.Column := ⟨a.a,a.smooth,a.compact,fun u hu => mem_of_mem_nhds (hV u hu)⟩
  exact ⟨R,b,hV,fun _ _ => rfl,fun _ h => ⟨h.graph,h.active⟩⟩

theorem profile_factor {O : Set (E d)} {x : E d} (ho : IsOpen O) (hx : x ∈ O) :
    ∃ b : Polar.Factor O, (∀ I t, b.f I t ≠ 0 → L.profileValue a (t,I) ≠ 0) ∧
      ∀ᶠ I in 𝓝 x, ∀ t, b.f I t = L.profileValue a (t,I) := by
  obtain ⟨χ,hχ,hc,hs,h₁⟩ := Critical.smooth_mask (isCompact_singleton (x := x))
    (U := O) (fun u h => ho.mem_nhds (mem_singleton_iff.mp h ▸ hx))
  let f := fun I t => (χ I : ℂ) * L.profileValue a (t,I)
  let e := fun q : E d × Rare.Box.Point d => ((coord d).symm q.2,q.1)
  have he : ContDiff ℝ ∞ e := ((coord d).symm.contDiff.comp contDiff_snd).prodMk contDiff_fst
  have hh : ContDiff ℝ ∞ (fun q : E d × Rare.Box.Point d => f q.1 (Angular.project q.2)) := by
    have hu := (L.profile_smooth a).comp he
    simp only [Function.comp_def,e,down,FourierLocal.torus,ContinuousLinearEquiv.apply_symm_apply] at hu
    exact (Complex.ofRealCLM.contDiff.comp (hχ.comp contDiff_fst)).mul hu
  have hk : ∀ I ∉ tsupport χ, ∀ t, f I t = 0 := by
    intro I hI t
    simp [f,image_eq_zero_of_notMem_tsupport hI]
  refine ⟨⟨f,hh,tsupport χ,hs,hc,hk⟩,fun _ _ => right_ne_zero_of_mul,?_⟩
  filter_upwards [h₁ _ (mem_singleton _)] with I hI t
  simp [f,hI]

end Site

theorem sampled_point (c : C.Choice) (h : ℝ) (k : lattice d) :
    c.sampled (PhaseShift.point c.offset h k) h := by
  obtain ⟨z,rfl⟩ := (integerAction d).surjective k
  exact ⟨z,rfl⟩

end BerryTabor.Canonical.Unity
