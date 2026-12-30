# Sources and attribution

Adam Henriksson, [A Proof of the Scalar Berry–Tabor Conjecture](paper.pdf), revised 30 December 2026. The [Zenodo series](https://doi.org/10.5281/zenodo.25763803) contains the following versions as of that date.

- [Version 1](https://doi.org/10.5281/zenodo.25763804), 29 December 2026. *Poisson statistics for prevalent integrable Hamiltonians in the semiclassical limit*.
- [Version 2](https://doi.org/10.5281/zenodo.25783520), 30 December 2026. *A Proof of the Scalar Berry–Tabor Conjecture*. The paper and the scalar Lean archive supply the sources for this repository. The separate extension draft is outside its scope.

| Version 2 file | SHA-256 |
| --- | --- |
| `BerryTabor-Scalar.pdf` | `96c5ba86057c34c994a3cf65a949d635ba7411f0d4c303bedfa499acd8cabe93` |
| `BerryTabor-Scalar.zip` | `d6aac3aba3b8f26b1f02beb06ca8f7f4601f8a1eab26556eb627bdea192e03f6` |

The [paper](paper.pdf) and [LaTeX source](paper.tex) are unchanged. The [proof map](END_TO_END.md) comes from the archive, with references to archived build logs removed. The [original module checksums](provenance/inputs.tsv) identify the sources used in the port. The [snapshot checksums](provenance/SHA256SUMS) cover the submitted files except the checksum list itself.

The original development uses Lean 4.34.1. The port uses Lean 4.37.1 and the Mathlib revision in [lakefile.toml](lakefile.toml). The library consists of the 1,485 modules needed by the four imports in [BerryTabor.lean](BerryTabor.lean). The archive retains the other modules, original build tools and verification logs. The port adds Lean module headers, public imports and exposed definitions. It also updates proofs, imports, declaration visibility and elaboration settings for changes in Lean and Mathlib.

Page 11 of the preprint discloses AI assistance with the research, programs and a manuscript draft, and credits GPT-6.3 Astra with the main AI contributions to the proof. OpenAI Codex (GPT-6) assisted with the port, the independent comparison statements, the proofs connecting them to the library, the verification workflow, documentation and metadata. The [formalization metadata](formalization.yaml) list related work and earlier Lean developments.

Original material and adaptations © 2026 Adam Henriksson. Distributed under [Creative Commons Attribution 4.0 International](LICENSE). Cited works and dependencies retain their respective licences.
