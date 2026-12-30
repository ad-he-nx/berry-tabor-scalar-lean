module

public import BerryTabor.PhysicalSymbolLaw

@[expose] public section


/-! # Realizing physical Hamiltonian jets by action jets -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Angular
open Transport Division
open scoped ContDiff
variable {d n k : ℕ}

namespace SymbolLaw
variable (G : SymbolLaw d k) {O : Set (E d)} {e : E d → ℝ}
    {α : PhasePoint d → E d} {w : PhasePoint d}

def sample (n : ℕ) (α : PhasePoint d → E d) (v : Angular.Input d (n+k)) :=
  G.read (JetSection.realize v ∘ α)

theorem sample_smooth (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ (fun w : Angular.Input d (n+k) × Left.Data d =>
      G.sample n α w.1 w.2) :=
  G.family (a := fun w => JetSection.realize w.1 (α w.2))
    (JetSection.section_smooth.comp (contDiff_fst.prodMk (hα.comp contDiff_snd)))

theorem realizes (he : ContDiff ℝ ∞ e) (x : E d) :
    Flat n (JetSection.realize (jet n (fun _ => e) () x) - e) x := by
  intro i hi
  have hr : ContDiff ℝ ∞ (JetSection.realize (jet n (fun _ => e) () x)) :=
    JetSection.section_smooth.comp (contDiff_const.prodMk contDiff_id)
  rw [iteratedFDeriv_sub (hr.of_le (by simp)) (he.of_le (by simp))]
  exact sub_eq_zero.mpr (congrFun (congrArg Prod.snd
    (JetSection.jet_realize (k := n) he x)) ⟨i,by omega⟩)

theorem substitute (hα : ContDiff ℝ ∞ α) (he : ContDiff ℝ ∞ e) :
    Flat n (G.sample n α (jet (n+k) (fun _ => e) () (α w)) - G.read (e ∘ α)) (0,w) := by
  let v := jet (n+k) (fun _ => e) () (α w)
  have hr : ContDiff ℝ ∞ (JetSection.realize v) :=
    JetSection.section_smooth.comp (contDiff_const.prodMk contDiff_id)
  exact G.flat (hr.comp hα) (he.comp hα)
    ((realizes (n := n+k) he (α w)).comp (hr.sub he) hα)

theorem on_open (hα : ContDiff ℝ ∞ α) (ho : IsOpen O) (he : ContDiffOn ℝ ∞ e O)
    (hw : α w ∈ O) {H : PhasePoint d → ℝ} (hh : H =ᶠ[𝓝 w] e ∘ α)
    {σ : Left.Data d → ℂ} (hs : σ =ᶠ[𝓝 ((0:ℝ),w)] G.read H) :
    Flat n (G.sample n α (jet (n+k) (fun _ => e) () (α w)) - σ) (0,w) := by
  obtain ⟨g,hg,hge⟩ := JetSection.extend ho hw he
  rw [← (jet_local d (n+k)).germ (H := fun _ => g) (H' := fun _ => e) (j := ()) hge]
  have h : H =ᶠ[𝓝 w] g ∘ α :=
    hh.trans (hge.symm.comp_tendsto hα.continuous.continuousAt)
  exact (G.substitute hα hg).congr (EventuallyEq.rfl.sub (hs.trans (G.eventual h)))

end SymbolLaw
end BerryTabor.Canonical.Unity
