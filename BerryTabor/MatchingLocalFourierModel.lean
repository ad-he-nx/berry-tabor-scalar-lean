module

public import BerryTabor.MatchingLocalFourierRefine
public import BerryTabor.MatchingLocalFourierResidual
public import BerryTabor.MatchingLocalFourierBridge

@[expose] public section


/-!
# Weyl bound from fixed scalar configuration chart equations

The coordinate system, principal matrices and partition of unity are
fixed once. The only analytic condition on the true operator beyond
self-adjointness is the local principal equation.
-/

noncomputable section
namespace BerryTabor.Toroidal

open MeasureTheory Set Topology Filter UnitAddTorus Angular FourierLocal
open Rare.Box (Point Label)
open scoped ContDiff Classical

variable {M X : Type} [MeasurableSpace M] [MeasurableSpace X] {m : Measure M}
    {π : X → M} {μ : Measure X} {d : ℕ} {J K : Type} [Fintype J] [Fintype K]
    {C : BasePartition m J d} {A : Atlas C π μ}
    {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

/-- The principal matrix in each fixed configuration chart and a
relative estimate for all lower terms. -/
structure FourierSystem (A : Atlas C π μ) (H : X → ℝ) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) where
  coordinates : C.Coordinates
  symbol : J → Principal d
  same : ∀ i t, t ∈ (C.chart i).domain → (C.chart i).localCut.val t ≠ 0 →
    ∀ ξ, H ((A.chart i).phase (t,ξ)) = (symbol i).val t ξ
  local_eq : ∀ i, ∃ E : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v : (P h).domain,
    (symbol i).Equation h (C.frame.channel i (v : Lp ℂ 2 m))
      (C.frame.channel i (P h v)) E (‖(v:Lp ℂ 2 m)‖ + ‖P h v‖)

namespace FourierSystem

variable (S : FourierSystem A H P)

theorem contract (i : J) (v : Lp ℂ 2 m) : ‖C.frame.channel i v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← C.frame.square v]
  exact Finset.single_le_sum (f := fun j => ‖C.frame.channel j v‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

def frozen (B : Windows d K) (l : J × K) := (S.symbol l.1).val (B.center l.2)

theorem estimate (B : Windows d K) {η δ : ℝ}
    (hη : (Fintype.card J : ℝ) * (2 * η^2) ≤ δ) {h : ℝ}
    (hr : ∀ i (v : (P h).domain),
      (S.symbol i).Residual B h (C.frame.channel i (v : Lp ℂ 2 m))
        (C.frame.channel i (P h v)) (η*(‖(v:Lp ℂ 2 m)‖ + ‖P h v‖))) :
    (S.coordinates.refine B).frame.Estimate (P h) (sampleLevel (S.frozen B) h) δ := by
  intro v
  choose z hz ht using fun i => hr i v
  refine ⟨fun l => z l.1 l.2,?_,?_⟩
  · rintro ⟨i,j⟩ k
    rw [S.coordinates.channel]
    exact hz i j k
  rw [Fintype.sum_prod_type]
  simp only [S.coordinates.channel]
  have hs (i : J) : ∑ j, ‖z i j - cut B j (C.frame.channel i (P h v))‖^2 ≤
      2 * η^2 * (‖(v:Lp ℂ 2 m)‖^2 + ‖P h v‖^2) := by
    have hu := pow_le_pow_left₀ (norm_nonneg _) (ht i) 2
    rw [pack_sq,mul_pow] at hu
    refine hu.trans ?_
    have he := mul_nonneg (sq_nonneg η) (sq_nonneg (‖(v:Lp ℂ 2 m)‖ - ‖P h v‖))
    linarith only [he]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hη (by positivity)

theorem fine (R r η : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∃ (I : Type) (_ : Fintype I) (B : Windows d I),
      (S.coordinates.refineAtlas B A).weights.Frozen H (S.frozen B) R r ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i (v : (P h).domain),
        (S.symbol i).Residual B h (C.frame.channel i (v : Lp ℂ 2 m))
          (C.frame.channel i (P h v)) (η*(‖(v:Lp ℂ 2 m)‖ + ‖P h v‖)) := by
  choose E hE using S.local_eq
  choose ρ hρ hp using fun i => (S.symbol i).prepare (C₀ := E i) (R := R) hη hr
  have hh : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ i, x < ρ i :=
    eventually_all.mpr fun i => nhdsWithin_le_nhds (gt_mem_nhds (hρ _))
  obtain ⟨ε,hε,he⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and hh).exists
  obtain ⟨I,_,B,b,hb,ho,hs⟩ := Windows.exists_control (fun i => (S.symbol i).summable)
    (fun i => (S.symbol i).nonneg) (show 0 < ε from hε)
  have hc (i) := hp i B hb ho (hs i).1 ((hs i).2.trans (he i).le)
  refine ⟨I,_,B,?_,?_⟩
  · apply Atlas.frozen
    rintro ⟨i,j⟩ t ht hn ξ hξ
    rw [S.coordinates.localCut] at hn
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hn
    rw [show ((S.coordinates.refineAtlas B A).chart (i,j)).phase (t,ξ) =
      (A.chart i).phase (t,ξ) from rfl,S.same i t ht hv]
    exact (hc i).1 j t hu ξ hξ
  filter_upwards [eventually_all.mpr hE,eventually_all.mpr (fun i => (hc i).2)]
    with h heq hx
  intro i v
  exact hx i (add_le_add (contract _ _) (contract _ _)) (heq i v)

include S in
theorem localFourier (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) :
    LocalFourier μ H P d := by
  refine ⟨hs,fun R r δ hr hd => ?_⟩
  have hc : Continuous (fun η : ℝ => (Fintype.card J : ℝ) * (2 * η^2)) := by fun_prop
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, (Fintype.card J : ℝ) * (2 * η^2) < δ :=
    (hc.continuousWithinAt (x := 0)).eventually (gt_mem_nhds (by simpa using hd))
  obtain ⟨η,hη,hh⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and he).exists
  obtain ⟨I,_,B,hw,heq⟩ := S.fine R r η hr hη
  refine ⟨J × I,inferInstance,(S.coordinates.refine B).frame,
    (S.coordinates.refineAtlas B A).weights,S.frozen B,
    fun j => (S.symbol j.1).continuous _,fun j => (S.symbol j.1).proper _,
    hw,heq.mono fun _ hu => S.estimate B hh.le hu⟩

end FourierSystem
end BerryTabor.Toroidal
