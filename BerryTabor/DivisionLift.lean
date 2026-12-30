module

public import BerryTabor.DivisionWindows
public import BerryTabor.DivisionShiftVector

@[expose] public section


/-! # Exact lifting with one displacement collar for all phases -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology MeasureTheory IntegralActions Symbol Toroidal Stationary
open scoped ContDiff

variable {d n : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {D : Set (Space d)} {ψ : Space d → ℂ}
    {t : ℝ} {q p : E d × E d → E d} {r : E d × E d}
    {G : Patch q p r t} {W : Window G} {C : W.Column}

theorem shift_room {U : Set (Input d)} (hc : ∀ u ∈ tsupport C.a, U ∈ 𝓝 u) :
    ∃ V ∈ 𝓝 (0 : Space d), ∀ u ∈ tsupport C.a, ∀ v ∈ V,
      slideBack (u,v) ∈ interior U := by
  let L := (slideBack (d := d)) ⁻¹' interior U
  have hl : IsOpen L := isOpen_interior.preimage (by unfold slideBack; fun_prop)
  have he : tsupport C.a ×ˢ {(0 : Space d)} ⊆ L := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    rw [show v = 0 from mem_singleton_iff.mp hv]
    change slideBack (u,0) ∈ interior U
    simpa [slideBack] using mem_interior_iff_mem_nhds.mpr (hc u hu)
  obtain ⟨_,V,_,ho,ha,hv,hh⟩ := generalized_tube_lemma C.compact isCompact_singleton hl he
  exact ⟨V,ho.mem_nhds (hv (mem_singleton _)),fun _ hu _ hw => hh ⟨ha hu,hw⟩⟩

namespace Charts
variable (R : Charts d n Y) {a : R.Data}

def Room (a : R.Data) := ∀ i, (R.W i).Room (a i)

def angleAt (i : Fin n) (I y : Space d) :=
  Angular.project (coord d ((R.G i).z (y,I)).1)

def Lifted (a c : R.Data) (b : Polar.Factor D) (ψ : Space d → ℂ) : Prop :=
  ∀ i, (c i).a = lift (R.G i).S (R.t i) (a i).a b ψ

theorem lift_exists (ha : R.Room a) :
    ∃ V ∈ 𝓝 (0 : Space d), ∀ (b : Polar.Factor D) (ψ : Space d → ℂ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      ∃ c : R.Data, R.Lifted a c b ψ ∧ R.Room c := by
  choose U hu he using fun i => shift_room (C := a i) (ha i)
  refine ⟨⋂ i, U i,iInter_mem.mpr hu,?_⟩
  intro b χ hχ hk hs
  have hh (i) : tsupport (lift (R.G i).S (R.t i) (a i).a b χ) ⊆
      interior (R.W i).enlarge.U := by
    intro v hv
    obtain ⟨⟨u,w⟩,⟨hx,hw⟩,rfl⟩ := lift_support _ _ (a i).compact b hk hv
    exact he i u hx w (mem_iInter.mp (hs hw) i)
  exact ⟨fun i => ⟨_,lift_smooth (R.G i).smooth (R.t i) (a i).smooth (a i).compact b hχ hk,
    lift_compact _ _ (a i).compact b hk,(hh i).trans interior_subset⟩,fun _ => rfl,
    fun i _ h => mem_interior_iff_mem_nhds.mp (hh i h)⟩

variable {R} {c : R.Data} {b : Polar.Factor D}

theorem Lifted.trace (he : R.Lifted a c b ψ) (hψ : ψ 0 = 1)
    (i : Fin n) (I y : Space d) :
    (c i).onGraph I y = (a i).onGraph I y * b.f I (R.angleAt i I y) := by
  by_cases hy : (y,I) ∈ (R.G i).D
  · rw [Window.Column.onGraph,Window.Column.onGraph,dite_eq_left hy,dite_eq_left hy,he i,
      lift_zero (R.G i).smooth _ b hψ _ y I ((R.G i).good _ hy)]
    rfl
  simp [Window.Column.onGraph,hy]

theorem Lifted.packet {θ : Offset d} {A : Polar.Map (State d) Y}
    (he : R.Lifted a c b ψ) (ha : R.represents a θ A)
    {h : ℝ} (hh : 0 < h) (k : lattice d) :
    R.packet c h (PhaseShift.point θ h k) = A h (PhaseShift.input b ψ θ h k) := by
  rw [PhaseShift.input,map_sum]
  simp_rw [map_smul,ha _ hh,Charts.packet,Finset.smul_sum]
  rw [Finset.sum_comm (s := PhaseShift.active b θ h k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vector_lift b (he i) θ hh k,map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

end Charts
end BerryTabor.Canonical.Division
