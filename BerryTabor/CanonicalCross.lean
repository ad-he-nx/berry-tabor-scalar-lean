module

public import BerryTabor.CanonicalOperator
public import BerryTabor.RareNonstationaryKernel
public import BerryTabor.StationaryFamilyTopology

@[expose] public section


/-! # Common integration variables for two unrelated canonical patches -/
noncomputable section
namespace BerryTabor.Canonical.Cross
open Stationary MeasureTheory Set
open scoped ComplexConjugate

abbrev Triple (d : ℕ) := E d × E d × E d
abbrev Split (d : ℕ) := E (d+(d+d)) ≃L[ℝ] Triple d
abbrev Params {d : ℕ} (L R : Set (E d)) := ℝ × L × R

variable {d : ℕ} {L R : Set (E d)}

def left (e : Split d) (S : E d × E d → ℝ) (t : ℝ)
    (u : Params L R) (v : E (d+(d+d))) : ℝ :=
  (2 * Real.pi) * phase S t ((e v).1,(e v).2.1,u.2.1.val)

def right (e : Split d) (T : E d × E d → ℝ) (s : ℝ)
    (u : Params L R) (v : E (d+(d+d))) : ℝ :=
  (2 * Real.pi) * phase T s ((e v).1,(e v).2.2,u.2.2.val)

def amp (e : Split d) (a b : Input d → ℂ)
    (u : Params L R) (v : E (d+(d+d))) : ℂ :=
  conj (a (u.1,(e v).1,(e v).2.1,u.2.1.val)) * b (u.1,(e v).1,(e v).2.2,u.2.2.val)

def auxL (e : Split d) := Set.range fun v : E d => e.symm (0,v,0)
def auxR (e : Split d) := Set.range fun v : E d => e.symm (0,0,v)

end BerryTabor.Canonical.Cross
