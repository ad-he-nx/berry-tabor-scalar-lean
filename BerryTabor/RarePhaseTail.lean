module

public import BerryTabor.RarePolarRight
public import BerryTabor.ConcentrationRapidStar

@[expose] public section


/-!
# Removing the distant incoming actions

A Weyl operator with compactly supported midpoint symbol may be
localized on the right, with an error negligible to every order.
This permits the translated graph amplitude to remain inside the
original action chart.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Polar
open Symbol IntegralActions Toroidal Toroidal.Angular
open RapidModes (TestCut)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {d : ℕ} {D : Set (Space d)} {A : Map (Angular.Physical d) Y}

theorem Factor.collar (b : Factor D) (θ : Offset d) (ho : IsOpen D) :
    ∃ c : TestCut D, ∀ K, Remainder K (b.op θ * (1-c.A θ)) := by
  obtain ⟨S,hS,hc,h⟩ := b.compact
  obtain ⟨χ,hχ,hχ',hin,he⟩ := RapidModes.smooth_smaller hc
    (U := D) (fun _ hx => ho.mem_nhds (hS hx))
  let a : TestCut D := ⟨χ,hχ,hχ',hin⟩
  have ha : S ⊆ tsupport a.χ := fun x hx => subset_tsupport _ (show a.χ x ≠ 0 from
    (show a.χ x = 1 from (he _ hx).eq_of_nhds).trans_ne one_ne_zero)
  obtain ⟨ψ,hψ,hψ',hout,he'⟩ := RapidModes.smooth_smaller a.compact
    (U := D) (fun _ hx => ho.mem_nhds (a.inside hx))
  let c : TestCut D := ⟨ψ,hψ,hψ',hout⟩
  refine ⟨c,fun K => ?_⟩
  have hs : Within (fun i => Toroidal.adj (mono (K+1) 0 b.harmonics i)) (tsupport a.χ) := by
    intro x hx i
    unfold RapidModes.AgreeAt
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds (show x ∉ S from fun hn => hx (ha hn))]
      with y hy
    funext k
    unfold mono
    split <;> simp [Toroidal.adj,harmonics,Angular.coeff,avg,h y hy]
  have hr := (localized (a := a) (b := c) (Nat.succ_pos K) he'
    (b.represented θ (K+1)).star hs).star
  have hc' : star (1 - c.A θ) = 1 - c.A θ := by
    funext h
    change star (1 - c.A θ h) = 1 - c.A θ h
    exact (star_sub (1 : Operator d) (c.A θ h)).trans
      (congrArg₂ (· - ·) (star_one _) (c.selfAdjoint θ h))
  rw [star_mul,star_star,hc'] at hr
  exact hr.weaken (by omega)

theorem Factor.tail (b : Factor D) (θ : Offset d) (ho : IsOpen D) (hA : small 0 A) :
    ∃ c : TestCut D, ∀ K, small K (b.lift θ A - after (b.lift θ A) (actionOperator θ c)) := by
  obtain ⟨c,hc⟩ := b.collar θ ho
  refine ⟨c,fun K => ?_⟩
  have he : b.lift θ A - after (b.lift θ A) (actionOperator θ c) =
      after A (pullFamily (torusUnitary d) (b.op θ * (1-c.A θ))) := by
    funext h
    apply ContinuousLinearMap.ext
    intro x
    simp only [lift,after,actionOperator,pullFamily,pulled_apply,Pi.sub_apply,Pi.mul_apply,
      Pi.one_apply,sub_apply,mul_apply_eq_comp,ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.apply_symm_apply,map_sub]
    rfl
  rw [he]
  apply small.after_bounded hA
  obtain ⟨C,hC,hc⟩ := hc K
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with h hh
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (identify_bound _)).trans
    ((comp_identify_le (torusUnitary d).symm _).trans hh)

end BerryTabor.Polar
