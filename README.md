# The Alon-Tarsi conjecture at the orders p + m

The paper *A modular criterion for the Alon-Tarsi conjecture at orders p + m* (`p-plus-m/`) with its LaTeX sources and
a Lean 4 formalisation of parts of it. Further papers on the orders p + m will be added to this repository.

| Directory | Content |
|---|---|
| `p-plus-m/` | *A modular criterion for the Alon-Tarsi conjecture at orders p + m*: LaTeX sources and PDF |
| `lean/` | Lean 4 formalisation (Lean 4.34.0, Mathlib v4.34.0): the library of the paper, with the library `AlonTarsiOrders` of *The Alon-Tarsi conjecture at orders 26, 94 and 118*; `lake env lean Verify.lean` prints the formalised statements and their axioms |
| `tex/` | build rules and style file of the papers |

## Building

```
make p-plus-m                          # the PDF (needs tectonic)
cd lean && lake exe cache get && lake build && lake env lean Verify.lean
```

## Earlier versions

The preprint *The Alon-Tarsi conjecture at orders 26, 94 and 118* (hexagon:2611.01286v1) cites its formalisation as
tag `alon-tarsi-26-v1` of https://github.com/totallyunknown/latin-squares-lean and its programs and data as tag
`alon-tarsi-26-v1` of https://github.com/totallyunknown/alon-tarsi-orders-code. The library `AlonTarsiOrders` in
`lean/` starts from that version.

## Licence

The Lean sources are released under the Apache License 2.0 (`lean/LICENSE`). The file
`lean/AlonTarsiPPlus/External/SchurWeyl.lean` (Schur-Weyl duality) is taken from the ATLAS project,
https://github.com/facebookresearch/atlas-lean, commit `05362230a4112ef05e9ef8b83c3ac791aaace5dc`, Apache License 2.0;
it was ported from Lean/Mathlib v4.36.0 to v4.34.0, and its header records the origin and the changes.
