# pplus7: computing W_p(P*) for n = p + 7

This program accompanies the paper "The Alon-Tarsi conjecture at the orders p + 7 up to 344" (Part II; its companion
"A modular criterion for the Alon-Tarsi conjecture at orders p + m" is cited as Part I). Theorem 3.13 of the paper reduces
the Alon-Tarsi conjecture for n = p + 7 (p > 7 prime) to one residue, W_p(P*) mod p: if it is nonzero, then
v_p(D_(p+7)) = 3 and the conjecture holds for n = p + 7. The program computes this residue as described in
Appendix A:

1. evaluate the eight shift coefficients C_0, ..., C_7 of P* modulo p at many points (z, r_1, ..., r_4) by
   the point formula of Theorem A.4 (a Grassmann/Pfaffian computation, exact modulo p);
2. reconstruct the symmetrized sector polynomials R_d^sym(z, lambda) by interpolation on a grid, within the
   degree bounds of Proposition A.5 and Remark A.6 (Section A.4, Lemma A.9);
3. contract them with the radial moments (Proposition A.7, Lemma A.8) into the functional W_p(P*) of (3.11),
   using the integral series H_mu of Lemma 3.12 (b).

At one point, step 1 builds the rows of Part I, Lemma 2.8 (one for each set of pairwise disjoint blocks of sizes 1, 3, 4, 5, 6,
with {0} excluded as a singleton block, whose complement is a union of canonical pairs), then l, l', K, K', G, G',
checks d_i != 0 and g_j != 0 (Lemma 3.7), forms S by (A.1), inverts the 224 x 224 matrix M_0, forms the fermionic
action (A.2) on the 112 three-set fermions, expands its exponential modulo eps^8 in the 2^14-dimensional Grassmann
algebra of the singletons and reads off (A.3). The same steps work modulo p^3 when all pivots are units.

All arithmetic is exact: residues modulo p (or modulo a product of primes, see below) in Montgomery form with
128-bit intermediate sums, and integers modulo p^3 for the contraction. There is no floating point.

## Build

C++17, the standard library and pthreads; nothing else.

```
make                 # plain g++ build, gives ./pplus7  (make NATIVE=1 adds -march=native)
```

or with CMake:

```
cmake -S . -B build && cmake --build build -j    # gives build/pplus7  (-DPPLUS7_NATIVE=ON for -march=native)
```

Both use `-O3`. `-march=native` is optional; it does not change any result.

## Commands

`pplus7 help [COMMAND]` lists the options with their defaults. Progress lines go to stderr (`--quiet` turns
them off, `--live` turns them on when stderr is not a terminal); results go to stdout.

- `pplus7-point z r0 r1 r2 r3 [--prime P]`: C_0, ..., C_7 at one point modulo the prime P (default 113,
  7 < P < 2^62). The radii r0..r3 belong to the pair blocks {0,1}, {2,3}, {4,5}, {6,7} (r_1..r_4 in the
  paper). Degenerate points (beta = 0, F = 0) are reported with exit code 10 or 2.
  - `--check FILE` evaluates every line `tag z r0 r1 r2 r3 | c0 ... c7` of FILE and compares with the stored
    values.
  - `--lanes L` (L = 1, 2, 4, 8, 16) evaluates the point for P and the L - 1 next primes below it in one
    pass and compares each lane with the single-prime evaluator.
  - `--no-weyl` disables the symmetry reduction of the traces (a check; same values, slower).
- `pplus7-grid --primes P1,P2,... --out FILE`: a grid that is regular modulo every listed prime. Defaults:
  80 values of z (`--nfit 78` for interpolation, `--nhold 2` withheld), `--nodes 18` radii per z and keys
  with entries at most 17 and sum at most `--total 38`, i.e. 13468 keys per z (Section A.4). The search is
  deterministic and gives the same file on every platform. File format: one line `z fit r_0 ... r_17` per z
  (fit = 1 for an interpolation value, 0 for a withheld one).
- `pplus7-run GRID --primes P1,... --out PREFIX [--threads T] [--limit N]`: the marked values at every grid
  point. The primes are grouped, in the given order, into composite lane moduli below 2^62, and all lanes
  are evaluated in one pass. Since only P* modulo p enters (Theorem 3.13), working modulo a product of
  primes and reducing afterwards is exact; all pivots are units of the product (a column without a unit is
  combined with other rows until the pivot is one; only if that fails, the primes of that lane are evaluated
  one by one). Output: one file `PREFIX-pP.txt` per prime with lines `z<z>_<x>_<a>_<b>_<c> C_0 ... C_7`.
- `pplus7-repair GRID VALUES --prime P --out PREFIX`: replaces every grid radius divisible by P (then
  T = r_1 r_2 r_3 r_4 vanishes modulo P and the odd sectors cannot be divided by T) by the smallest admissible
  radius modulo P, or chooses all radii of that z anew for P alone, and evaluates the affected keys again.
  Writes `PREFIX-grid.txt` and `PREFIX-values.txt` (all other values copied).
- `pplus7-prove GRID VALUES --prime P [--threads T]`: reconstruction of R_0^sym, ..., R_7^sym, contraction,
  the controls, the sector values rho_0, ..., rho_7, W_p(P*) and the verdict for n = p + 7 (7 < P < 2^21).
  `--write-blocks PREFIX` also writes the elementary blocks of each sector to `PREFIX-sectorD.txt`.
- `pplus7-contract FILE1,FILE2,... --prime P [--threads T]`: the same contraction, controls S_0, ..., S_8,
  rho_0, ..., rho_7, W_p(P*) and verdict from stored elementary blocks (lines `d q g1 g2 g3 g4 coef`, the
  files together holding all eight sectors), without point values. The blocks of the ten primes are in
  `../data/blocks`.

## Controls printed by pplus7-prove

For each sector d:

- `missing 0`: every needed point value is present;
- `holdouts 1`: the z-interpolant agrees with the two withheld z-values;
- `symmetric 1`: the reconstructed coefficient tensor is fully S_4-symmetric, although only the
  S_3-symmetry of the marked values was used;
- the degrees `zdeg`, `ind`, `tot` lie within the bounds for R_d (Proposition A.5, Remark A.6);
- `valuation_failures 0`: in every term of W_p of every elementary block the radial weight M(alpha, d+j, l) is
  divisible by the power of p in j! (j+d)! l! (Lemma 3.12 (b), Lemma A.8).

Over all sectors: S_N(P*) mod p for N = 0, ..., 8 must equal (Z_4, 0, ..., 0, -7 Z_4 D_8) (control (a) of Section A.4.4,
Part I, Proposition 2.2). The verdict is printed only if all controls pass.

## How the results were obtained

The ten primes of Theorem 1.1 (p = 113, 139, 181, 199, 211, 241, 283, 293, 317, 337, i.e. n = 120, 146, 188,
206, 218, 248, 290, 300, 324, 344) were computed together:

```
pplus7 pplus7-run grids/grid.txt --primes 113,139,181,199,211,241,283,293,317,337 --out values --threads T
pplus7 pplus7-repair grids/grid.txt values-pP.txt --prime P --out repaired-pP          # for each P
pplus7 pplus7-prove repaired-pP-grid.txt repaired-pP-values.txt --prime P --threads T   # for each P
```

The grid `grids/grid.txt` has 80 values of z times 13468 keys, 1 077 440 points. It was made by an earlier
version of `pplus7-grid` that did not yet require every radius to be a unit modulo every prime; the current
version adds that condition and therefore gives a different grid, on which `pplus7-repair` changes nothing.
To reproduce the computation exactly, use the stored grids: `grids/grid.txt` for the run and
`grids/repaired-pP-grid.txt` (the grid written by the repair) for each prime. `pplus7-run` groups the ten
primes into two composite lane moduli (113 139 181 199 211 241 283 293 = 2385494660287341877 and
317 337 = 106829), so every point is evaluated once for all ten primes (about 90 CPU hours). `pplus7-repair`
replaces, for each prime, the radii divisible by that prime and evaluates the affected keys again (between
5 333 and 100 404 keys). Finally `pplus7-prove` runs once per prime and writes the elementary blocks (`--write-blocks`, stored in `../data`).
Every control passed for every prime. That run contracted the blocks with an earlier, compensated form of the functional;
on 2026-12-05 the stored blocks were contracted again with W_p by `pplus7-contract` (current code), with the results:

| p | n = p + 7 | W_p(P*) | D_n / p^3 mod p | rho_0 ... rho_7 |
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

All ten values are nonzero, so v_p(D_n) = 3 and the Alon-Tarsi conjecture holds for these n.

## Reproduction check

On 2026-12-05 the package was built fresh (`make`) and `pplus7 pplus7-contract` was run on the decompressed files
of `../data/blocks/p<p>/` for each of the ten primes (`--threads 4`, 3 s for p = 113 to 76 s for p = 337). The output
is the table above in every entry (rho_0, ..., rho_7, W_p(P*), D_n / p^3 mod p, A_6(n,1) / p mod p), with
`valuation_failures 0` in all 80 sectors and S_N(P*) for N = 0, ..., 8 equal to the expected values; the residues
D_n / p^3 and A_6(n,1) / p are those of the original run.

## Independent check of the row data

`make rowcheck && ./rowcheck` builds the bosonic data, the fermion bilinears and the singleton rows a second way,
directly from the closed row formula of Part I, Lemma 2.8 (blocks listed in a different order than in `src/template.cpp`), and
compares them entry by entry with the evaluator's template (signs, normal order, radius exponents, orders in z, and the
exclusions of Section 3.1). Expected output: 92, 192 and 1422 entries, 0 mismatches, exit code 0 (control (d) of
Section A.4.4). Changing a sign or an order in `check/rowcheck.cpp` produces mismatches.
