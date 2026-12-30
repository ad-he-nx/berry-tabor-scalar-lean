module

public import BerryTabor.ConcentrationWeylOperator
public import BerryTabor.IntegralActions
public import BerryTabor.WeylBound

@[expose] public section


/-!
# The scalar diagonal and the operator norm of the lower orders

A finite toroidal expansion with a norm remainder differs from its
principal Weyl quantization by a bounded operator of order h. A scalar
principal mode acts diagonally on the full Fourier basis.
-/

noncomputable section

namespace BerryTabor.Weyl

open Symbol Filter Set Topology IntegralActions Toroidal
open Rare.Box (Point Label site)
open scoped Classical

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {L : Submodule ℤ E} {θ : ℝ → J → E}
    {K : ℕ} {p : ℕ → Modes J E L} {Q : Family (Op J L)}

theorem leading (hK : 0 < K) (hp : Represents θ K Q p) :
    Remainder 1 (Q - fun h => quant θ h (p 0)) := by
  let f (i : ℕ) := liftPower i (fun h => quant θ h (p i))
  have hs : Remainder 1 (∑ i ∈ (Finset.range K).erase 0, f i) := by
    refine Remainder.sum _ fun i hi => ?_
    have hn := (Finset.mem_erase.mp hi).1
    exact (lift_order i (quant_bound θ (hp.nice i))).weaken (by omega)
  have he : expand θ K p = (fun h => quant θ h (p 0)) + ∑ i ∈ (Finset.range K).erase 0, f i := by
    rw [expand_sum,← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hK)]
    congr 1
    funext h
    simp [liftPower]
  have hh := hp.error.weaken (show 1 ≤ K from hK)
  rw [he,← sub_sub] at hh
  simpa only [sub_add_cancel] using hh.add hs

theorem principal_diag (θ : ℝ → J → E) {H : J → E → ℝ}
    (hp : Nice (principal H L)) (h : ℝ) (j : J) (n : L) :
    quant θ h (principal H L) (e j n) = (H j (h • ((n:E) + θ h j)) : ℂ) • e j n := by
  have hs : Supported (principal H L) {0} := by
    intro k hk
    have hn : (k : E) ≠ 0 := fun h => hk (Finset.mem_singleton.mpr (Subtype.ext h))
    funext j x
    simp [mode,Symbol.principal,hn]
  rw [quant_supported θ h hs,Finset.sum_singleton,wave_apply θ h 0 (hp.good 0).bounded]
  simp [mode,Symbol.principal,mid]

theorem vanishes {A : Type*} [NormedRing A] {B : Family A} (hB : Remainder 1 B) :
    Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := hB
  have hh : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ht := hh.const_mul C
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _)
  simpa only [pow_one] using hb

variable {d : ℕ}

def toLattice (z : Label d) : lattice d :=
  ⟨(coord d).symm (fun i => (z i : ℝ)), (member _).mpr ⟨z,(coord d).apply_symm_apply _⟩⟩

theorem coord_lattice (z : Label d) :
    coord d (toLattice z) = fun i => (z i : ℝ) :=
  (coord d).apply_symm_apply _

theorem toLattice_bijective (d : ℕ) :
    Function.Bijective (toLattice (d := d)) := by
  constructor
  · intro z w h
    have hh := congrArg (fun x : lattice d => coord d x.val) h
    simp only [coord_lattice] at hh
    exact funext fun i => Int.cast_injective (α := ℝ) (congrFun hh i)
  intro x
  obtain ⟨z,hz⟩ := (member x.val).mp x.property
  exact ⟨z,Subtype.ext ((coord d).injective ((coord_lattice z).trans hz.symm))⟩

def fourierLabels (d : ℕ) : Label d ≃ Unit × lattice d :=
  (Equiv.ofBijective _ (toLattice_bijective d)).trans (Equiv.punitProd _).symm

def fourierBasis (d : ℕ) : HilbertBasis (Label d) ℂ (F Unit (lattice d)) :=
  HilbertBasis.mk ((basis Unit (lattice d)).orthonormal.comp
    (fourierLabels d) (fourierLabels d).injective)
    (by rw [(fourierLabels d).surjective.range_comp,HilbertBasis.dense_span])

theorem fourierBasis_apply (z : Label d) :
    fourierBasis d z = e () (toLattice z) := by
  simp only [fourierBasis,HilbertBasis.coe_mk]
  rfl

theorem site_lattice (h : ℝ) (u : Space d) (z : Label d) :
    coord d (h • ((toLattice z : Space d) + u)) = site (coord d u) h z := by
  rw [map_smul,map_add,coord_lattice]
  rfl

end BerryTabor.Weyl

