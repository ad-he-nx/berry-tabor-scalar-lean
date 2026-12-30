module

public import BerryTabor.LeadingSampleHigher
public import BerryTabor.RareHadamard

@[expose] public section


/-!
# Principal profiles at a blown-up lattice site

Dividing a smooth symbol by a power of h at x + h z gives a polynomial
leading profile in z. We only need the consequence that every bounded
such profile is constant. Taking finite differences lowers the degree
and avoids any choice of coordinates or Taylor expansion.
-/
noncomputable section
namespace BerryTabor.Sampling
open Set Filter Topology IntegralActions Toroidal
open scoped ContDiff
variable {d n : ℕ} {x : Space d} {f g : ℝ × Space d → ℂ}

def Expanded (x : Space d) (n : ℕ) (f g : ℝ × Space d → ℂ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ z, f (h,x+h • z) = (h:ℂ)^n * g (h,z)

theorem divide (hf : ContDiff ℝ ∞ f) (hz : ∀ y, f (0,y) = 0) :
    ∃ b : ℝ × Space d → ℂ, ContDiff ℝ ∞ b ∧ ∀ h y, f (h,y) = (h:ℂ)*b (h,y) := by
  let a (z : Space d × ℝ) := f (z.2,z.1)
  have ha : ContDiff ℝ ∞ a := hf.comp (contDiff_snd.prodMk contDiff_fst)
  refine ⟨fun z => Hadamard.quotient a (z.2,z.1) 1,
    ((Hadamard.quotient_smooth ha).comp
      (contDiff_snd.prodMk contDiff_fst)).clm_apply contDiff_const,?_⟩
  intro h y
  have he := Hadamard.quotient_eq ha y h
  have hh : Hadamard.quotient a (y,h) h =
      h • Hadamard.quotient a (y,h) 1 := by rw [← map_smul,smul_eq_mul,mul_one]
  rw [hh,Complex.real_smul] at he
  simpa only [a,hz,sub_zero] using he.symm

def step (v : Space d) (f : ℝ × Space d → ℂ) (z : ℝ × Space d) :=
  f (z.1,z.2 + z.1 • v) - f z

theorem difference (hf : ContDiff ℝ ∞ f) (v : Space d) :
    ∃ b : ℝ × Space d → ℂ, ContDiff ℝ ∞ b ∧
      ∀ h y, f (h,y+h • v) - f (h,y) = (h:ℂ)*b (h,y) := by
  exact divide (f := step v f) (by unfold step; fun_prop) (by simp [step])

theorem translate_constant {p : Space d → ℂ} {B : ℝ} (hb : ∀ z, ‖p z‖ ≤ B)
    (v : Space d) (ht : ∀ z, p (z+v) - p z = p v - p 0) : p v = p 0 := by
  let c := p v - p 0
  have hp (n : ℕ) : p (n • v) - p 0 = n • c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,succ_nsmul,← ih,add_comm (p _ - _),← show p (n • v + v) - p (n • v) = c from ht _]
      abel
  by_contra hn
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hN⟩ := exists_nat_gt ((B+B) / ‖c‖)
  have hh := (norm_sub_le (p (n • v)) (p 0)).trans (add_le_add (hb _) (hb _))
  rw [hp,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hh
  exact (not_lt_of_ge hh) ((div_lt_iff₀ hc).mp hN)

theorem bounded_profile (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (he : Expanded x n f g)
    {B : ℝ} (hb : ∀ z, ‖g (0,z)‖ ≤ B) (v : Space d) : g (0,v) = g (0,0) := by
  induction n generalizing f g B v with
  | zero =>
    have hv (z : Space d) : g (0,z) = f (0,x) := by
      have hh : (fun h => g (h,z)) =ᶠ[𝓝[>] (0:ℝ)] fun h => f (h,x+h • z) := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        rw [he h hh,pow_zero,one_mul]
      have hv := (show Continuous (fun h => g (h,z)) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0)
      have ht := (show Continuous (fun h => f (h,x+h • z)) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0)
      simpa using tendsto_nhds_unique (hv.tendsto.congr' hh) ht.tendsto
    rw [hv v,hv 0]
  | succ n ih =>
    obtain ⟨q,hq,ht⟩ := difference hf v
    let a (u : ℝ × Space d) := g (u.1,u.2+v) - g u
    have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
    have hq' : Expanded x n q a := by
      intro h hh z
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne')
      rw [← ht,add_assoc,← smul_add,he h hh,he h hh,pow_succ]
      simp only [a]
      ring
    have hB (z : Space d) : ‖a (0,z)‖ ≤ B+B :=
      (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
    exact translate_constant (p := fun z => g (0,z)) hb v
      (fun z => by simpa [a] using ih hq ha hq' hB z)

end BerryTabor.Sampling
