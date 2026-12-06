# The Alon-Tarsi conjecture at the orders p + m

Papers on the Alon-Tarsi conjecture for even orders n = p + m with a prime p, with their LaTeX sources and a Lean 4
formalisation of parts of them.

| Directory | Paper | Status |
|---|---|---|
| `p-plus-3-and-5/` | *The Alon-Tarsi conjecture at orders 26, 94 and 118* | preprint hexagon:2611.01286v1 |
| `p-plus-m/` | *A modular criterion for the Alon-Tarsi conjecture at orders p + m* | preprint hexagon:2612.00574 (tag `p-plus-m-v1`) |
| `p-plus-7/` | *The Alon-Tarsi conjecture at the orders p + 7 up to 344* | preprint (cited version: tag `p-plus-7-v1`) |

| Directory | Content |
|---|---|
| `p-plus-7/code/`, `p-plus-7/data/` | C++17 programs for the computation of the orders p + 7, and the reconstructed data for the ten primes with SHA-256 checksums |
| `lean/` | Lean 4 formalisation (Lean 4.34.0, Mathlib v4.34.0): library `AlonTarsiOrders` for *orders 26, 94 and 118*, library `AlonTarsiPPlus` for *orders p + m* and *the orders p + 7*, and the shared library `Common`; `lake env lean Verify.lean` prints the formalised statements and their axioms |
| `tex/` | build rules and style file of the papers |

## Building

```
make                                   # all PDFs (needs tectonic); or make p-plus-m, make p-plus-7, ...
cd lean && lake exe cache get && lake build && lake env lean Verify.lean
cd p-plus-7/code && make && ./pplus7 help
```

## Earlier versions

The preprint *The Alon-Tarsi conjecture at orders 26, 94 and 118* (hexagon:2611.01286v1) cites its formalisation as
tag `alon-tarsi-26-v1` of https://github.com/totallyunknown/latin-squares-lean and its programs and data as tag
`alon-tarsi-26-v1` of https://github.com/totallyunknown/alon-tarsi-orders-code. The programs and data stay in that
repository; the library `AlonTarsiOrders` in `lean/` starts from the cited version, unchanged.

## Licence

The Lean sources are released under the Apache License 2.0 (`lean/LICENSE`). The file
`lean/AlonTarsiPPlus/External/SchurWeyl.lean` (Schur-Weyl duality) is taken from the ATLAS project,
https://github.com/facebookresearch/atlas-lean, commit `05362230a4112ef05e9ef8b83c3ac791aaace5dc`, Apache License 2.0;
it was ported from Lean/Mathlib v4.36.0 to v4.34.0, and its header records the origin and the changes.
