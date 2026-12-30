module

public import BerryTabor.DivisionGain
public import BerryTabor.LocalTraceProportion

@[expose] public section


/-! # Exact first-order division for individual window columns -/

noncomputable section
namespace BerryTabor.Canonical.Window.Column
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff

variable {d : ℕ} {q p : E d × E d → E d} {t : ℝ} {r : E d × E d}
    {G : Patch q p r t} {W : Window G}
    {C D : W.Column} {U : Set (Input d)}

theorem eval_ae (A : W.Column) (h : ℝ) (J : E d) :
    ∀ᵐ x, A.normalizedVector h J x = columnScale d t h * state G.S t A.a h J x := by
  filter_upwards [Lp.coeFn_smul (columnScale d t h) (rawVector G.smooth A.smooth A.compact t h J),
    (state_mem G.smooth A.smooth A.compact t h J).coeFn_toLp] with x hx hy
  rw [normalizedVector,vector,hx,Pi.smul_apply,rawVector,hy,smul_eq_mul]

theorem divide_within
    (hz : ∀ I y, C.onGraph I y = 0)
    (hu : ∀ u ∈ tsupport C.a, U ∈ 𝓝 u) :
    ∃ B : W.Column, tsupport B.a ⊆ U ∧
      (∀ u ∈ tsupport B.a, ∃ x, (u.1,x,u.2.2) ∈ tsupport C.a) ∧
      ∀ h : ℝ, 0 < h → ∀ J, C.normalizedVector h J = h • B.normalizedVector h J := by
  have he (x : E d) (y : E d × E d) (ha : C.a (0,x,y) ≠ 0) :
      GeneratedAt q p t G.z G.S y ∧ x ≠ q (G.z y) := by
    have hy : y ∈ G.D := W.enlarge.inside _ (C.inside (subset_closure ha))
    refine ⟨G.good _ hy,fun hh => ha ?_⟩
    rw [hh]
    simpa [onGraph,hy] using hz y.2 y.1
  obtain ⟨b,hb,hk,hs,hb',h⟩ := Division.gain_within G.smooth G.pos.ne'
    C.smooth C.compact he hu
  have hin : tsupport b ⊆ W.enlarge.U := by
    intro u hv
    obtain ⟨x,hx⟩ := hb' u hv
    have hh := C.inside hx
    exact hh
  let B : W.Column := ⟨b,hb,hk,hin⟩
  refine ⟨B,hs,hb',?_⟩
  intro s hh J
  apply Lp.ext
  filter_upwards [C.eval_ae s J,B.eval_ae s J,Lp.coeFn_smul s (B.normalizedVector s J)]
    with x hx hy ht
  rw [hx,ht,Pi.smul_apply,hy,h s hh J x,Complex.real_smul,mul_left_comm]

theorem divide (hz : ∀ I y, C.onGraph I y = 0) :
    ∃ B : W.Column, ∀ h : ℝ, 0 < h → ∀ J,
      C.normalizedVector h J = h • B.normalizedVector h J := by
  obtain ⟨B,_,_,hh⟩ := divide_within (U := univ) hz (fun _ _ => univ_mem)
  exact ⟨B,hh⟩

end BerryTabor.Canonical.Window.Column
