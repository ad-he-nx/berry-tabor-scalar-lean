module

public import BerryTabor.DivisionCompact

@[expose] public section


/-! # Exact gain with support control for the original column variables -/

noncomputable section
namespace BerryTabor.Canonical.Division
open Stationary MeasureTheory Filter Set Topology Critical
open scoped ContDiff

variable {d : ℕ} {S : E d × E d → ℝ} {t : ℝ} {a : Input d → ℂ}
    {U : Set (Input d)} {q p : E d × E d → E d} {z : E d × E d → E d × E d}

def encode (u : Input d) : Domain d := (u.1,restore u.2)
def decode (v : Domain d) : Input d := (v.1,rearrange v.2)

theorem encode_cont : Continuous (encode (d := d)) := by
  unfold encode restore
  fun_prop

theorem decode_cont : Continuous (decode (d := d)) := by
  unfold decode rearrange
  fun_prop

theorem decode_encode (u : Input d) : decode (encode u) = u := by
  simp [decode,encode,rearrange_restore]

theorem encode_decode (u : Domain d) : encode (decode u) = u := by
  simp [decode,encode,restore_rearrange]

theorem reorder_support (hc : HasCompactSupport a) :
    tsupport (reorder a) ⊆ encode '' tsupport a := by
  apply closure_minimal _ (hc.image encode_cont).isClosed
  intro u hu
  exact ⟨decode u,subset_closure hu,encode_decode u⟩

theorem recover_support {b : Domain d → ℂ} (hc : HasCompactSupport b) :
    tsupport (recover b) ⊆ decode '' tsupport b := by
  apply closure_minimal _ (hc.image decode_cont).isClosed
  intro u hu
  exact ⟨encode u,subset_closure hu,decode_encode u⟩

theorem gain_within (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hz : ∀ x y, a (0,x,y) ≠ 0 → GeneratedAt q p t z S y ∧ x ≠ q (z y))
    (hu : ∀ u ∈ tsupport a, U ∈ 𝓝 u) :
    ∃ b : Input d → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧
      (∀ u ∈ tsupport b, ∃ x, (u.1,x,u.2.2) ∈ tsupport a) ∧
      ∀ h : ℝ, 0 < h → ∀ J x, state S t a h J x = h * state S t b h J x := by
  have hz' : ZeroOnCritical (exponent S t) (reorder a) := by
    intro u h
    by_contra hn
    obtain ⟨hg,hne⟩ := hz (rearrange u).1 (rearrange u).2 hn
    exact hne (stationary_position hs ht rfl hg h)
  have hc' : HasCompactSupport (reorder a) :=
    (hc.image encode_cont).of_isClosed_subset (isClosed_tsupport _) (reorder_support hc)
  have hu' (v : Domain d) (hv : v ∈ tsupport (reorder a)) : decode ⁻¹' U ∈ 𝓝 v := by
    apply decode_cont.continuousAt.preimage_mem_nhds
    obtain ⟨u,hn,rfl⟩ := reorder_support hc hv
    rw [decode_encode]
    exact hu u hn
  obtain ⟨b,hb,hk,hB,he⟩ := compact_gain hs ht (reorder_smooth ha hc).smooth hc' hz' hu'
  have hb' : ContDiff ℝ ∞ (recover b) := by
    apply hb.comp (f := encode)
    unfold encode restore
    fun_prop
  refine ⟨recover b,hb',(hk.image decode_cont).of_isClosed_subset
    (isClosed_tsupport _) (recover_support hk),?_,?_,?_⟩
  · intro u hv
    obtain ⟨w,hw,rfl⟩ := recover_support hk hv
    exact (hB hw).1
  · intro u hv
    obtain ⟨w,hw,rfl⟩ := recover_support hk hv
    obtain ⟨v,hv,heq⟩ := (hB hw).2
    obtain ⟨u,hu,rfl⟩ := reorder_support hc hv
    have hh : (u.1,u.2.2) = ((decode w).1,(decode w).2.2) := by
      simpa only [row,encode,decode,rearrange_restore] using heq
    refine ⟨u.2.1,?_⟩
    rw [← congrArg Prod.fst hh,← congrArg Prod.snd hh]
    exact hu
  intro h hh J x
  rw [← state_reorder,he h hh,phaseIntegral_eq]

end BerryTabor.Canonical.Division
