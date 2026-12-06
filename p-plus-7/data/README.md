# Elementary blocks of P* modulo p

For each of the ten primes p = 113, 139, 181, 199, 211, 241, 283, 293, 317, 337 (n = p + 7 = 120, 146, 188,
206, 218, 248, 290, 300, 324, 344) this directory holds the reconstructed sector polynomials of P* modulo p
in the elementary basis, one gzip file per sector:

```
blocks/p<p>/sector<d>.txt.gz      d = 0, ..., 7
SHA256SUMS                        SHA-256 of every file below this directory
```

## Format

Each line `d q g1 g2 g3 g4 coef` is one elementary block

    t^(d+q) u^q T^[d] e_1^g1 e_2^g2 e_3^g3 e_4^g4    with coefficient coef in [0, p),

where e_1, ..., e_4 are the elementary symmetric polynomials in lambda_i = r_i^2, T = r_1 r_2 r_3 r_4 and
[d] = d mod 2. In terms of the sector polynomials: C_d(z, r) = T^[d] R_d(z, lambda) and

    R_d^sym(z, lambda) = sum over the lines of sector d of coef * z^q * e_1^g1 e_2^g2 e_3^g3 e_4^g4  (mod p),

where R_d^sym is the S_4-symmetrization of R_d (the average of the marked values over the four choices of the
marked radius) and z^q in C_d corresponds to t^(d+q) u^q in P*. The files hold the sectors d = 0, ..., 7 of
the positive part; the sectors -d follow from the exchange symmetry, which gives rho_0 = W_p(sector 0) and
rho_d = 2 W_p(sector d) for d >= 1.

Normalization: the blocks are R_d = C_d / T^[d], exactly as reconstructed by `pplus7-prove --write-blocks`
from the point values (code in `../code`).

## Block counts per sector

| p | d = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| 113 | 119058 | 96205 | 75705 | 58267 | 43480 | 31635 | 22306 | 15034 |
| 139 | 119239 | 96360 | 75847 | 58374 | 43557 | 31676 | 22361 | 15269 |
| 181 | 119433 | 96558 | 75975 | 58499 | 43651 | 31709 | 22385 | 15317 |
| 199 | 119510 | 96604 | 76021 | 58526 | 43654 | 31713 | 22414 | 15216 |
| 211 | 119520 | 96627 | 76055 | 58505 | 43685 | 31746 | 22410 | 15285 |
| 241 | 119613 | 96681 | 76100 | 58576 | 43673 | 31779 | 22437 | 15240 |
| 283 | 119671 | 96734 | 76135 | 58618 | 43736 | 31789 | 22456 | 15350 |
| 293 | 119694 | 96751 | 76146 | 58587 | 43727 | 31808 | 22441 | 15311 |
| 317 | 119716 | 96762 | 76156 | 58622 | 43693 | 31772 | 22452 | 15328 |
| 337 | 119739 | 96761 | 76198 | 58630 | 43740 | 31810 | 22453 | 15271 |

## Recomputing W_p(P*) from the blocks

Without point values, from the blocks alone (build `../code` first, see its README):

```
p=139
for d in 0 1 2 3 4 5 6 7; do gzip -dc blocks/p$p/sector$d.txt.gz > /tmp/p$p-sector$d.txt; done
../code/pplus7 contract $(ls /tmp/p$p-sector*.txt | paste -sd, -) --prime $p --threads 8
```

This prints, per sector, W_p(sector d), the valuation check of the radial weights (Lemma A.8) for every block and
S_0, ..., S_8 of the sector; then rho_0, ..., rho_7, the control S_N(P*) = (Z_4, 0, ..., 0, -7 Z_4 D_8) mod p
for N = 0, ..., 8, W_p(P*), D_n / p^3 and A_6(n, 1) / p modulo p, and the verdict. All ten primes were
recomputed this way and give

| p | n | W_p(P*) | D_n / p^3 mod p | rho_0 ... rho_7 |
|---|---|---|---|---|
| 113 | 120 | 101 | 100 | 26 15 62 20 22 60 2 7 |
| 139 | 146 | 44 | 12 | 59 135 23 88 50 30 137 78 |
| 181 | 188 | 74 | 160 | 71 104 65 165 150 9 136 98 |
| 199 | 206 | 76 | 44 | 180 29 7 94 39 101 183 40 |
| 211 | 218 | 107 | 45 | 157 175 155 163 198 74 153 87 |
| 241 | 248 | 176 | 40 | 229 181 214 188 6 139 23 160 |
| 283 | 290 | 108 | 198 | 42 66 118 0 87 191 107 63 |
| 293 | 300 | 228 | 118 | 82 259 260 282 41 163 20 0 |
| 317 | 324 | 145 | 57 | 41 198 45 168 100 34 275 235 |
| 337 | 344 | 18 | 152 | 79 81 135 302 111 209 142 307 |

with every control passed. One prime takes between a few seconds (p = 113) and about a minute (p = 337) on 4 threads.
