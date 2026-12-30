module

public import BerryTabor.UnitySite

@[expose] public section


/-!
# A finite smooth angular partition on a compact action collar

The cover can have different shear parameters, different configuration
coordinates and different choices of angular lift. Multiplying successive
remainders of the identity avoids dividing by a sum of bump functions.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}

open FourierLocal Angular

structure Panel (c : C.Choice) (S : C.Primitive) where
  site : Site c S
  weight : Weight d
  support : tsupport weight.f ⊆ site.region

namespace Panel
variable (A B : Panel c S)

def remove : Panel c S :=
  ⟨A.site,A.weight.multiply B.weight,(A.weight.multiply_sub B.weight).trans A.support⟩

theorem single (c : C.Choice) (S : C.Primitive) (x : Cover D) :
    ∃ B : Panel c S, ∀ᶠ y in 𝓝 (down x.val), B.weight.value y = 1 := by
  obtain ⟨A,ha⟩ := site_at c S x
  subst x
  obtain ⟨ψ,hψ,hk,hi,h1⟩ := Critical.smooth_mask (isCompact_singleton (x := A.chart.a.val))
    (U := A.region) (by intro x hx; rw [mem_singleton_iff.mp hx]; exact A.region_near)
  let W : Weight d := ⟨origin A.chart.a.val.1,ψ,hψ,hk,
    fun x hx => nearBox_cell _ (A.narrow _ (hi hx).1)⟩
  refine ⟨⟨A,W,hi⟩,?_⟩
  have ho : IsOpenMap (down (d := d)) :=
    ((project_open d).comp (coord d).toHomeomorph.isOpenMap).prodMap
      (show IsOpenMap (id : E d → E d) from fun s hs => by rwa [image_id])
  have he : ∀ᶠ y in 𝓝 A.chart.a.val, W.value (down y) = 1 := by
    filter_upwards [h1 _ rfl,A.region_near] with y hy hz
    rw [← W.at_cell (interior_subset (nearBox_cell _ (A.narrow _ hz.1)))]
    exact hy
  exact ho.nhds_le _ he

theorem refine (I : Finset (Panel c S)) :
    ∃ (n : ℕ) (f : Fin n → Panel c S), ∀ x : Angle d × E d,
      (∃ i ∈ I, i.weight.value x = 1) → (∑ i, (f i).weight.value x) = 1 := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0,Fin.elim0,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨n,f,hf⟩ := ih
    refine ⟨n+1,Fin.cons i (fun j => (f j).remove i),fun x hx => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,remove,Weight.multiply_value,← Finset.sum_mul]
    obtain ⟨j,hj,h⟩ := hx
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [h]
    rw [hf x ⟨j,hj,h⟩]
    ring

theorem partition (c : C.Choice) (S : C.Primitive) {K : Set (E d)}
    (hk : IsCompact K) (hi : K ⊆ D) :
    ∃ (n : ℕ) (f : Fin n → Panel c S),
      ∀ x ∈ K, ∀ t, (∑ i, (f i).weight.value (t,x)) = 1 := by
  classical
  let V (A : Panel c S) := interior {x | A.weight.value x = 1}
  have hh : univ ×ˢ K ⊆ ⋃ A : Panel c S, V A := by
    intro x hx
    let y : Cover D := ⟨sectionAt 0 x, mem_univ _,hi hx.2⟩
    obtain ⟨A,hA⟩ := single c S y
    rw [show down y.val = x from down_section 0 _] at hA
    exact mem_iUnion.mpr ⟨A,mem_interior_iff_mem_nhds.mpr hA⟩
  obtain ⟨I,hI⟩ := (isCompact_univ.prod hk).elim_finite_subcover V (fun _ => isOpen_interior) hh
  obtain ⟨n,f,hf⟩ := refine I
  refine ⟨n,f,fun x hx t => hf (t,x) ?_⟩
  obtain ⟨j,hj,he⟩ := mem_iUnion₂.mp (hI (show (t,x) ∈ univ ×ˢ K from ⟨mem_univ t,hx⟩))
  exact ⟨j,hj,show (t,x) ∈ {y | j.weight.value y = 1} from interior_subset he⟩

end Panel
end BerryTabor.Canonical.Unity
