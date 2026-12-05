# The Alon-Tarsi conjecture at orders 26, 94 and 118

Nils Juenemann. Preprint hexagon:2611.01286v1, https://hexagonmath.org/pdf/2611.01286v1.

The Alon-Tarsi conjecture says that for every even n the numbers of even and odd Latin squares of order n differ. It is
known for n = p ± 1 with p an odd prime, and n = 26 has been the smallest open order. The paper proves it for n = 26,
94 and 118, so that it holds for all even n ≤ 118. For n = p + 3 the conjecture follows whenever 4 K_6(p) ≢ 5 (mod p),
where K_6(p) = Σ_{j<p} j! 6^(-j); below 10^6 this fails only for p = 59729. For n = p + m the next p-adic digit is
reduced to a signed count of Latin rectangles with m rows, written as a pairing in an algebra with commuting and
anticommuting variables. For m = 5 a computer-assisted closed form gives a Kurepa-type criterion, which settles n = 94
and n = 118 and, with Glynn's theorem for one exceptional prime, all n = p + 5 with 7 ≤ p ≤ 300000.

| File | Content |
|---|---|
| `paper/` | LaTeX sources; `make p-plus-3-and-5` in the repository root builds the PDF |
| `The-Alon-Tarsi-conjecture-at-orders-26-94-and-118.pdf` | the preprint |

Formalisation: library `AlonTarsiOrders` in `../lean/`; the version cited in the preprint is tag `alon-tarsi-26-v1` of
https://github.com/totallyunknown/latin-squares-lean. Programs and data: https://github.com/totallyunknown/alon-tarsi-orders-code
(tag `alon-tarsi-26-v1`).
