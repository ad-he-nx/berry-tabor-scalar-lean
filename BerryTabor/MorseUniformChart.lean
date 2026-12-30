module

public import BerryTabor.MorseJoint

@[expose] public section


/-! # Construction of the common family in a neighborhood of the parameter origin -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology Stationary MeasureTheory
open scoped ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E m → ℝ}

variable [FiniteDimensional ℝ P]

theorem joint_exists (H : Hess (E m)) (hf : ContDiff ℝ ∞ f)
    (hc : ∀ᶠ p in 𝓝 0, fderiv ℝ (slice f p) 0 = 0)
    (hh : H.toContinuousLinearMap = (1/2:ℝ) • fderiv ℝ (fderiv ℝ (slice f 0)) 0) :
    Nonempty (Joint f) := by
  have hs : ∀ x y, H x y = H y x := by
    intro x y
    have he := ((smooth_slice hf 0).contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) x y
    change H.toContinuousLinearMap x y = H.toContinuousLinearMap y x
    simp only [hh,smul_apply,he]
  obtain ⟨L,q,hq,hL⟩ := diagonal_aux H hs m (by simp [E])
  obtain ⟨g,hg,hz,hg1,hg0,hi,he⟩ := parameter_normal H hf hc hh
  let T := (ContinuousLinearEquiv.refl ℝ P).prodCongr L
  let e := g.transHomeomorph T.toHomeomorph
  have he1 (z) : (e z).1 = z.1 := hg1 z
  have he0 (p) : e (p,0) = (p,0) := by
    change T (g (p,0)) = _
    rw [hg0]
    exact Prod.ext rfl (L.map_zero)
  have hez : e 0 = 0 := he0 0
  have hx : (0 : P × E m) ∈ e.source := hg

  have hy : (0 : P × E m) ∈ e.target := hez ▸ e.map_source hx
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    have hu := (e.continuousAt_symm hy).tendsto
    have h : e.symm 0 = 0 := by simpa only [hez] using e.left_inv hx
    rwa [h] at hu
  have hu : Tendsto T.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (T.symm.continuous.continuousAt (x := 0)).tendsto
  obtain ⟨D,hd,ho,hD⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds hy) (inter_mem (e.open_source.mem_nhds hx)
      (inter_mem (hu.eventually hi) (ht.eventually he))))
  refine ⟨⟨q,hq,e,he1,he0,D,ho,hD,fun _ h => (hd h).1,
    fun _ h => (hd h).2.1,?_,?_,?_⟩⟩
  · intro y h
    have hs' : ContDiffAt ℝ ∞ g.symm (T.symm y) := (hd h).2.2.1
    exact hs'.comp y T.symm.contDiff.contDiffAt
  · intro y h
    exact T.contDiff.contDiffAt.comp _ (hd h).2.2.2.1
  · intro y h
    have h1 := he1 (e.symm y)
    rw [e.right_inv (hd h).1] at h1
    have h2 : L (g (e.symm y)).2 = y.2 := congrArg Prod.snd (e.right_inv (hd h).1)
    rw [(hd h).2.2.2.2,hL,h2,← h1]

end BerryTabor.Morse
