module

public import BerryTabor.Realization

@[expose] public section


/-! # The finite normal form supplies quasimode data on a corrected grid -/
noncomputable section
namespace BerryTabor.Symbol
open Filter Set Topology
open scoped Classical

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [Nontrivial F] {d : ℕ} {V : PhaseBand} {r : Profile}
    {G : ChartModel d V r} {M : Model G F} {S : ℝ → SpectralBand}
    {W : Family (Operators F)} {B R Z : ℝ}

omit [Nontrivial F] in
lemma gram_ready (hZ : 0 ≤ Z) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ (T : ChartMap M (S h) W h B R Z) (s : Finset (G.grid h).Label),
      ‖ContinuousLinearMap.id ℂ _ - Matching.gramOperator
        (fun i : ↥s => (T.v i.val : T.E))‖ ≤ 3 / 4 := by
  obtain ⟨N,_,hn⟩ := G.count.bounded
  filter_upwards [hn,Matching.eventually_gram_bound d (mass := N) hZ, self_mem_nhdsWithin]
    with h hh hbound hp
  change 0 < h at hp
  intro T s
  apply hbound
  · have hs : (Fintype.card ↥s : ℝ) ≤ (G.grid h).size := by
      rw [Fintype.card_coe,Spectrum.size]
      exact_mod_cast Finset.card_le_univ s
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans hh
  intro i j
  have he : i.val = j.val ↔ i = j := Subtype.val_injective.eq_iff
  simpa only [he, ChartMap.v] using T.gram i.val j.val

namespace Model
variable (M)

def levels (W : Family (Operators F)) := energy M.C (twist W M.P)

omit [Nontrivial F] in
lemma same_principal (hp : M.C.c 0 (twist W M.P) = principal (G.H 0) G.L) :
    M.levels W 0 = G.H 0 :=
  funext fun j => funext fun x => energy_zero M.C (by unfold order; omega) hp j x


set_option maxHeartbeats 1200000 in
theorem realize (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (hj : ∀ᶠ h : ℝ in 𝓝[>] 0, (S h).J = Icc V.a V.b)
    (he : Egorov M S)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < G.threshold hd hε)
    (hw : Word M.C W) (hq : twist W M.P ∈ M.C.ops)
    (hp : M.C.c 0 (twist W M.P) = principal (G.H 0) G.L)
    (hl : Localized M.C G.charts.ω δ (d+2) (order d - 1) (twist W M.P)) :
    (G.corrected (M.levels W) (M.same_principal hp)).NormalForms S hd hε := by
  let Y := M.levels W
  let X := G.charts.spectrum G.L G.θ Y
  obtain ⟨B,R,Z,hB,hZ,hmap⟩ := he W hw
  obtain ⟨D,_,hcol⟩ := M.weyl _ hq (hermitian_twist W M.sa)
  obtain ⟨A,hA,hdecay⟩ := M.rapid.bound hq (weight d)
  have hi : ∀ j, MapsTo (Y 0 j) (G.charts.region j) (interior (Icc V.a V.b)) := by
    unfold Y
    rw [M.same_principal hp, interior_Icc]
    exact G.interior
  have hint := G.charts.interior_all G.L G.θ Y d (M.smooth _ hq) hi
  refine ⟨δ,A,B,R+B*D,hδ,hsmall,hA,hB,?_⟩
  filter_upwards [hmap,hcol,hint,hj,gram_ready (M := M) (S := S) (W := W)
    (B := B) (R := R) hZ, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with h hm hc hin hb hg hone
  intro hh
  obtain ⟨T⟩ := hm
  let p := G.charts.atlas G.L G.θ Y h hh
  let s := p.keep d δ
  let a := fun (i : ↥s) => column M.C (twist W M.P) h (p.chart i.val) (p.action i.val)
  let y := fun (i : ↥s) => ((X h).level i.val : ℂ) • M.e h i.val 0 +
    ∑' k, a i k • M.e h i.val k
  let rem := fun i : ↥s => T.P (T.v i.val) - T.transfer (y i)
  suffices Nonempty (Matching.NormalForm d (X h) (S h) p δ A B (R+B*D)) from this

  refine ⟨{ interior := fun i _ z hz => by rw [hb]; exact hin i z hz
            E := T.E
            P := T.P
            selfAdjoint := T.selfAdjoint
            basis := T.basis
            dom := T.dom
            eigen := T.eigen
            v := fun i => T.v i.val
            gram := hg T s
            F := F
            e := fun i => M.e h i.val
            U := fun _ => T.transfer
            a := a
            rem := rem
            modes := fun i => M.norm h i.val
            bounded := fun _ => T.bounded hw
            transfer := fun _ => rfl
            expansion := fun i => ?_
            support := fun i k => hl.support h (p.chart i.val) (p.action i.val) k
            decay := fun i k => hdecay h hh (le_of_lt hone) (p.chart i.val) (p.action i.val) k
            remainder := fun i => T.remainder hw i.val (y i) (hc hh i.val) }⟩
  exact (add_sub_cancel _ _).symm

end Model
end BerryTabor.Symbol
