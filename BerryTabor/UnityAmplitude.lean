module

public import BerryTabor.UnityPartition

@[expose] public section


/-!
# Realizing the angular partition by actual source columns

The column normalization already contains the reciprocal square root
of the shear determinant. The amplitude therefore includes the matching
positive factor. A compact cutoff in all variables retains the exact
graph values and hence their products with principal left symbols.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}

namespace Site
variable (A : Site c S)

abbrev q := C.q A.chart.i
abbrev p := C.p A.chart.i
abbrev t := A.chart.t
abbrev G := A.chart.piece.patch
abbrev unit := A.chart.piece.unit
def proj := project A.q A.p A.t

theorem proj_z (u : E d × E d) (hu : u ∈ A.G.D) : A.proj (A.G.z u) = u :=
  (A.G.good _ hu).1.2.2.1

theorem inverse {x : E d × E d} (hx : x ∈ A.chart.piece.source) :
    A.proj x ∈ A.G.D ∧ A.G.z (A.proj x) = x := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [A.proj_z u hu]
  exact ⟨hu,rfl⟩

theorem inside {x : E d × E d} (hx : x ∈ A.chart.piece.source) : x ∈ univ ×ˢ D := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨y,hy,_⟩ := A.chart.piece.inside _ hu
  rw [hy]
  exact y.property

def factor (u : E d × E d) : ℂ :=
  (A.unit:ℂ) * (Real.sqrt (A.t^d):ℂ) * (A.chart.piece.half u:ℂ)

theorem factor_smooth : ContDiff ℝ ∞ A.factor :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp A.chart.piece.smooth)

end Site

namespace Panel
variable (A : Panel c S)

def Realizes (a : A.site.W.Column) : Prop :=
  ∀ u ∈ A.site.G.D, a.a (0,A.site.q (A.site.G.z u),u) =
    A.site.factor u * (A.weight.f (A.site.G.z u) : ℂ)

theorem graph {a : A.site.W.Column} (ha : A.Realizes a)
    {x : E d × E d} (hx : x ∈ A.site.chart.piece.source) :
    a.a (0,A.site.q x,A.site.proj x) =
      A.site.factor (A.site.proj x) * (A.weight.f x : ℂ) := by
  obtain ⟨hu,hz⟩ := A.site.inverse hx
  simpa only [hz] using ha _ hu

theorem realize : ∃ a : A.site.W.Column, A.Realizes a := by
  let L := A.site
  let z := L.G.z
  have hc : IsCompact (L.location '' tsupport A.weight.f) :=
    A.weight.compact.image_of_continuousOn
      (fun x hx => (L.location_continuous (A.support hx).1).continuousWithinAt)
  obtain ⟨χ,hχ,hk,hi,h1⟩ := Critical.smooth_mask hc (U := L.W.U) (by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_interior_iff_mem_nhds.mp (A.support hx).2)
  let f (v : Input d) := L.factor v.2.2 * (A.weight.f (z v.2.2) : ℂ)
  let a := χ • f
  have hh : tsupport a ⊆ tsupport χ := tsupport_smul_subset_left χ f
  have hA : ContDiff ℝ ∞ a := by
    apply contDiff_iff_contDiffAt.mpr
    intro v
    by_cases hv : v ∈ tsupport χ
    · have hz := (L.G.good _ (L.W.inside v (hi hv))).1.1
      have hf : ContDiffAt ℝ ∞ f v :=
        (L.factor_smooth.contDiffAt.comp v contDiffAt_snd.snd).mul
          (Complex.ofRealCLM.contDiff.contDiffAt.comp v
            (A.weight.smooth.contDiffAt.comp v (hz.comp v contDiffAt_snd.snd)))
      exact hχ.contDiffAt.smul hf
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hv] with w hw
    change χ w • f w = 0
    rw [image_eq_zero_of_notMem_tsupport hw,zero_smul]
  refine ⟨⟨a,hA,hk.smul_right,fun v hv => ⟨v.2.1,hi (hh hv)⟩⟩,fun u hu => ?_⟩
  let w : Input d := (0,L.q (L.G.z u),u)
  change χ w • (L.factor u * (A.weight.f (L.G.z u):ℂ)) = L.factor u * (A.weight.f (L.G.z u):ℂ)
  by_cases hx : L.G.z u ∈ tsupport A.weight.f
  · have hw : w = L.location (L.G.z u) := Prod.ext rfl (Prod.ext rfl (L.proj_z _ hu).symm)
    have hχw : χ w = 1 := (h1 _ ⟨_,hx,hw.symm⟩).eq_of_nhds
    rw [hχw,one_smul]
  have he : A.weight.f (L.G.z u) = 0 := image_eq_zero_of_notMem_tsupport hx
  simp only [he,Complex.ofReal_zero,mul_zero,smul_zero]

def amplitude := A.realize.choose

theorem amplitude_realizes : A.Realizes A.amplitude := A.realize.choose_spec

theorem image_realizes {a b : A.site.W.Column} {g : Left.Data d → ℂ}
    (ha : A.Realizes a) (hg : a.Image b g)
    (hu : ∀ x ∈ tsupport A.weight.f, g (0,A.site.q x,A.site.p x) = 1) :
    A.Realizes b := by
  intro u h
  have hh := hg.2 (A.site.G.z u)
  unfold Window.Column.trace focus at hh
  rw [(A.site.G.good _ h).1.2.2.1] at hh
  rw [hh,ha u h]
  by_cases hx : A.site.G.z u ∈ tsupport A.weight.f
  · rw [hu _ hx,one_mul]
  rw [image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,mul_zero,mul_zero]

end Panel
end BerryTabor.Canonical.Unity
