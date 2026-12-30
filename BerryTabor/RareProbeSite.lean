module

public import BerryTabor.RareProbe
public import BerryTabor.RareMeasurable
public import BerryTabor.RareRegular

@[expose] public section


/-!
# Exposing scalar and linear coordinates of the actual probe

The identities below use the finite product of the compactly supported
bump laws. Joint measurability of densities follows from the branch data.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Probe
open Rare

variable {d : ℕ} {h A D κ δ : ℝ} {x y : CoeffVector d → ℝ}

/-- Scalar exposure with the same smooth weight as the compact probe. -/
def scalarSite (B : CoeffVector d → Branch (-1) 1 (A/2))
    (hf : Measurable (fun z : CoeffVector d × ℝ => (B z.1).f z.2))
    (hj : Measurable (fun z : CoeffVector d × ℝ => (B z.1).J z.2))
    (he : ∀ v, ∀ u ∈ Icc (-1 : ℝ) 1, x (insertConstant (v,u)) = (B v).f u)
    (hr : ∀ v, (B v).Regular D) (hD : 0 ≤ D) :
    Site (vectorLaw d) weight (vectorLaw d) x (A/2) D where
  expose := insertConstant
  preserves := insertConstant_law d
  branch := B
  branch_measurable := ae_of_all _ fun v => hf.comp (measurable_prodMk_left (x := v))
  level := ae_of_all _ he
  regular := ae_of_all _ hr
  measurable := Branch.joint_density (a := fun _ => -1) (b := fun _ => 1) B
    density_smooth.continuous.measurable measurable_const measurable_const hf hj
  D_nonneg := hD

/-- The order-two remainder data suffice for the Lipschitz estimate with
the absolute Jacobian parameter D=1. -/
def affineSite (hA : 0 < A) (hh : 0 ≤ h) (hs : h*D ≤ A/2)
    (G : CoeffVector d → ScalarAffine h A D)
    (hc : Measurable (fun v => (G v).c)) (hb : Measurable (fun v => (G v).B))
    (hr : Measurable (fun z : CoeffVector d × ℝ => (G z.1).R z.2))
    (hj : Measurable (fun z : CoeffVector d × ℝ => (G z.1).J z.2))
    (he : ∀ v, ∀ u ∈ Icc (-1 : ℝ) 1,
      x (insertConstant (v,u)) = (G v).c + (G v).B * u + h * (G v).R u) :
    Site (vectorLaw d) weight (vectorLaw d) x (A/2) 1 :=
  scalarSite (fun v => (G v).branch hA hh hs)
    (((hc.comp measurable_fst).add ((hb.comp measurable_fst).mul measurable_snd)).add
      (measurable_const.mul hr))
    ((hb.comp measurable_fst).add (measurable_const.mul hj)) he
    (fun v => (G v).regular) zero_le_one

/-- Independent redraw of one slope and the scalar coefficient. -/
def affineExposure (k : Fin d) {A' : ℝ} (hA : A ≤ A')
    (H : ∀ v, Nonempty (AffinePair
      (fun z => x (insertPair k (v,z))) (fun z => y (insertPair k (v,z))) h A' δ κ D)) :
    PairExposure (vectorLaw d) x y h A δ κ D (2*upper) where
  Background := CoeffVector d
  B := vectorLaw d
  μ := realLaw
  ν := realLaw
  law_v := scalar_law
  law_u := scalar_law
  expose := insertPair k
  preserves := insertPair_law k
  amplitude := A'
  lower := hA
  affine := ae_of_all _ H

/-- Two-point probability bound with the actual coefficient law. -/
theorem affine_joint (k : Fin d) {A' : ℝ} (hA' : A ≤ A')
    (H : ∀ v, Nonempty (AffinePair
      (fun z => x (insertPair k (v,z))) (fun z => y (insertPair k (v,z))) h A' δ κ D))
    (hx : Measurable x) (hy : Measurable y) (hh : 0 ≤ h) (hA : 0 < A)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hk : 0 < κ) (hk' : κ ≤ 1) (hs : h * D ≤ κ / 16 * A) :
    JointBound (vectorLaw d) x y A δ (32 * (2*upper)^2 / κ) :=
  (affineExposure k hA' H).joint hx hy (mul_nonneg (by norm_num) upper_nonneg)
    hh hA hδ hu hk hk' hs

end BerryTabor.Probe
