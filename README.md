# Lattice Cross-Polytopes in Dimensions Six and Seven: Classifications, Certified Bounds, and Structural Reductions

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))  
**Date:** 31 December 2026  
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/minkowski-cross-polytopes/releases/tag/v1.0.0)  
**Zenodo DOI:** [`10.5281/zenodo.25839550`](https://doi.org/10.5281/zenodo.25839550)

## Summary

Computer-assisted classification of non-Case-1 admissible superlattices for the unit cross-polytope in dimension six (p_6 = 256, p_6^* = 194, p_5 = 64), complete dimension-seven spectra for binary ranks r >= 3 and equality at 1536, improved free lower bound p_7^* >= 964 (kernel-checked in Lean v4.37.1 alongside 956 and 932), certified Fourier bounds (1536 <= p_7 <= 2892, 964 <= p_7^* <= 2882), structural and finite-torus exclusions, odd noncyclic shape reduction (487 to 325), and an improved asymptotic exponential upper bound strictly below 0.694606 with equality of ordinary and free limits. Unrestricted p_7, p_7^*, n >= 8, and the exact asymptotic base remain open.

## Repository Layout

- `paper/minkowski-cross-polytopes.tex` and `paper/minkowski-cross-polytopes.pdf`: archival manuscript (31 December 2026).
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: Lean 4.37.1 formalization.
- `verify/`: deterministic verification scripts.

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem reported as formally verified was independently checked by the unmodified stock Lean 4.37.1 kernel and `leanchecker` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original verification code and companion data are licensed under the MIT License (see `LICENSE`).
