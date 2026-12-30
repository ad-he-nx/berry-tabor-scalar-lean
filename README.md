# A Proof of the Scalar Berry–Tabor Conjecture

Adam Henriksson · [Preprint](paper.pdf) · [Zenodo v2, 30 December 2026](https://doi.org/10.5281/zenodo.25783520) · [Proof map](END_TO_END.md) · [Source history](NOTICE.md)

This Lean 4 development treats scalar semiclassical operators on a closed smooth manifold of dimension d ≥ 2. Fix a family of invariant tori and a rule prescribing the lower symbol coefficients from finite jets of the Hamiltonian. For a prevalent set of smooth Hamiltonians constant on the tori, the unfolded spectrum about a uniform origin converges in law to a Poisson point process of intensity one. The proportion of consecutive gaps greater than t tends to exp(−t) for each t ≥ 0.

The Hamiltonian stays fixed as h decreases to zero. The conclusions apply to every scalar realization satisfying the self-adjointness, symbol and kernel conditions in Section 3 of the paper. Existence of a realization for arbitrary coefficients is a separate question.

## Statements and proofs

[Challenge.lean](Challenge.lean) gives the definitions and four statements independently of the proof library. [Solution.lean](Solution.lean) proves them using [BerryTabor](BerryTabor.lean). [comparator.json](comparator.json) lists the full declaration names. The first three are in `BerryTabor.Canonical.Unity` and the fourth is in `BerryTabor.Annular`.

| Declaration | Result | Supporting declarations |
| --- | --- | --- |
| [`cotangent_model`](Challenge.lean#L696) | Smooth cotangent coordinates and the unique normalized phase volume for a measured position atlas | [Cotangent geometry](BerryTabor/RephaseBundle.lean) and [smooth structure](BerryTabor/RephaseManifold.lean) |
| [`scalar_classical`](Challenge.lean#L712) | Theorem 1 for full classical symbols. Regularity of the action Hessian almost everywhere, absolute continuity, band enumeration and count, the Poisson limit and exponential gap tail | [prevalent](BerryTabor/ScalarPrevalent.lean#L34), [Realizes.finite](BerryTabor/ClassicalRealization.lean#L36) and [energy_null](BerryTabor/UnityLevelNull.lean#L24) |
| [`scalar_classical_band`](Challenge.lean#L740) | Corollary 2 for a fixed band and a prescribed quantization. The band remains admissible and its level count tends to infinity | [Band stability](BerryTabor/BandStable.lean#L48) and [size_unbounded](BerryTabor/BandStableSpectrum.lean#L28) |
| [`annular_poisson`](Challenge.lean#L843) | Proposition 3 for shifted Fourier multipliers on the flat torus. Every character sector has a Poisson limit | [annular_poisson](BerryTabor/SectorExample.lean#L40) and [character spaces](BerryTabor/SectorCharacterSpace.lean) |

For Theorem 1, every neighborhood of zero in the space of invariant variations admits a compactly supported perturbation law. The same law works for every background. The exceptional set can depend on that background. The library also proves the [common Borel set formulation](BerryTabor/ClassicalPoisson.lean#L23) and the [finite expansion version](BerryTabor/ScalarEndToEnd.lean#L41).

The full inverse image of the band must lie in the covered region and have positive phase volume. Every level in the band is counted with its multiplicity. The uniform origin may range over any fixed subinterval of positive length in phase-volume coordinates, scaled by h⁻ᵈ.

Proposition 3 uses the full band and divides the unfolded coordinates by the order Nᵈ of the translation group. The result gives a marginal limit for each character. Independence across sectors remains outside the claim.

The Fourier multiplier kernel calculation in Section 3 and the sufficient condition for smooth unfolding in Section 9 are arguments in the paper only. The [metadata](formalization.yaml) describe the formalization and the preprint's disclosure of AI assistance. The preprint reports no independent review.

## Reproducing the checks

The [toolchain](lean-toolchain) selects Lean 4.37.1. The [Lake manifest](lake-manifest.json) pins Mathlib and all dependencies. With Elan, Git and Python 3.11 or later installed, run the following from the repository root.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

The cache step downloads compiled dependencies. The build compiles 1,485 library modules. Set `LEAN_NUM_THREADS` to limit parallel work on machines with less available memory. Each library module uses one Lean worker.

Only the four statements in Challenge have proof placeholders. The audit checks the transitive axiom dependencies of the corresponding proofs in Solution. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

For a local comparison on Linux with Comparator and bubblewrap installed, run `bash scripts/verify-comparator.sh`. The [Palomar workflow](.github/workflows/preflight.yml) runs the full mechanical preflight for the selected commit. A mechanical pass is separate from editorial review and registration.

## Licence

[Creative Commons Attribution 4.0 International](LICENSE). The [source history](NOTICE.md) identifies both Zenodo versions, the input checksums and the changes made for this port.
