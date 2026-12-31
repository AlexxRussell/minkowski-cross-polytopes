# Independent Verification Summary (II-16)

All standalone verification scripts in this directory are portable, contain zero bare `assert` statements, and run identically under `python3 -B` and `python3 -B -O`.

## Scripts and Certified Outputs

| Script / Artifact | Check performed | Result |
|---|---|---|
| `replay_witnesses.py` | Direct enumeration of all nonzero elements for `26` explicit witnesses in dimensions `4, 5, 6, 7` (incl. `p_4 >= 18`, `p_5 = 64`, all `7` order-`256` classes with exact Table 3 ball counts `133,141,61,117,125,109,93`, `d6_free_160` (`83/80`, 4 ties), `p_6^* = 194`, both order-`964` free classes, `958` (`3` free + `1` ord), `956`, `932`, `936`, `915`, `888`, `1296`, `544` x 2, `1536` rank-6) plus `1` corrupted negative control | PASS identically under `-B` and `-B -O` (`witness_replay_b.json` == `witness_replay_bo.json`) |
| `verify_certs_o_safe.py` | 192-bit Arb verification of `cert_M6_ord.json` (`<= 1315`), `cert_M7_ord.json` (`<= 1148`), `cert_M9_ord.json` (`<= 1515`), plus sharp `[7,4]_5` (`4/5`, `624` nonzero words) and `[7,3]_7` (`7/7`, `342` nonzero words) code witnesses | PASS identically under `-B` and `-B -O` (`certs_replay_b.log` == `certs_replay_bo.log`, `certs_receipt.json`) |
| `verify_asymptotic_rate.py` + `rate_parameters.txt` | Exact rational (`fractions.Fraction`) verification of the 24-direction shifted-Legendre asymptotic bound (`0` dirs `< 0.736`, `1` dir `< 0.70`, `24` dirs `< 0.694606` with log margin `6.828560e-07`) plus strict negative control (`0.694605` rejected) | PASS identically under `-B` and `-B -O` (`rate_replay_b.log` == `rate_replay_bo.log`) |
| `short_perp_bounds.py` | Exact 40-digit hyperplane-slice packing integrals for short annihilator vectors (`720`, `1440`, `1920`, `2160`, `2304`, `2592`, `18432/7`, `2880`) | Included for reproducibility |

## Exhaustive Dimension-5 and Dimension-6 C++20 Classification Replay Digests

All three primary C++20 programs compiled cleanly (`clang++ -std=c++20`) and exited with status `0` (zero time-cap aborts), and an independent invariant-factor implementation reproduced all four dimension-5 and dimension-6 tables byte-for-byte:

| Program / Table | Run / Scope | SHA-256 Digest | Verified Result |
|---|---|---|---|
| `cyclic.cpp` | `./cyclic 6 720 4800 lift a.tsv` | src `749e7138...` / data `fde57f2b...` | Non-Case-1 cyclic: `8,798` ord (max `198`), `94` free (max `150`); Case-1: `410,366` ord (max `210`), `108,986` free (max `194`) |
| `extension.cpp` | `./extension 6 720 4800 bound a.tsv b.tsv` | src `8e9e576a...` / data `09789e5b...` | Noncyclic dim 6: `126,860` ord (max `256`), `4,110` free (max `160`) |
| `case1.cpp` | `./case1 121 720 21600 fast` | src `764c95fc...` / data `0a77b7d2...` | `600` indices `121..720`: `23,543` faithful reps in `[121, 210]` (`2,480` free), `0` rows above `210` |
| Independent invariant-factor cross-check (`second.txt`) | Dim 5 (`cyclic5.txt`, `noncyclic5.txt`, `0.01s`) & Dim 6 (`cyclic6.txt`, `noncyclic6.txt`, `12.90s`) | `d9ccc030...` / `97b59c1e...` / `c5a0215e...` / `adbcf1a2...` | Dim 5 noncyclic `324` ord (max `64`), `2` free (max `8`); Dim 6 noncyclic `126,860` ord, `4,110` free; byte-identical match |

## Companion Lean `v4.37.1` Suite (`lean/`)

Four `module`-mode Lean `v4.37.1` files (`NewFree964`, `NewFree956`, `Periodic`, `DoubleTest`) verify admissibility of the two order-`964` cyclic free witnesses, the non-Case-1 rank-`2` free witnesses `956` and `932`, the general subgroup-realization lemma, and the general variable-multiplier Fourier-doubling bound. All `25` audited declarations use strictly standard axioms (`NewFree964` is axiom-free), and all `4` modules pass `leanchecker`.

## Scope Notice

Unrestricted `p_7` and `p_7^*` (binary ranks `0, 1, 2`, including rank-0 odd cyclic primes and composites and the `325` remaining odd noncyclic shapes), exact maxima for `n >= 8`, and the exact asymptotic base in `[1/2, 0.694606)` remain open. Additional large exhaustive enumerations (`d = 7` ranks `>= 3`, equality at `1536`, `487 -> 325` odd noncyclic shape reduction, `97` rank-`1` weight-`2` primes, `77` rank-`2` primes, and rank-`2` composites/lifts) and the continuous Fourier SOS certificates (`d15`, `t8r`, `y6`, `j3r`, `u8r`, `u11`, `w21`, `amb1111`, `M = 13, 15`) are archived with their primary digests in the campaign evidence logs.
