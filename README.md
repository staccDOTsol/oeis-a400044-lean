> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# OEIS A400044 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12822` (OEIS A400044: optimal `g`-Golomb ruler thresholds).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `OEISA400044.lean` (`302` lines, `14,034` bytes, SHA256 `32c70792c67d03bbe7bbe3023390ab7dd869042d50bcfb17385f1d165a6143aa`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `OeisA400044.complement_card`: For any duplicate-free `S ⊆ {0, ..., D}`, `S.length + (complement D S).length = D + 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
2. `OeisA400044.candidate_complement_card`: For any `0`-normalized candidate `S ⊆ {0, ..., g + 2 * n - 2}` with `S.length = g + n` (`n >= 1`), `(complement (g + 2 * n - 2) S).length = n - 1` (independent of `g`).
   Axioms: `[propext, Classical.choice, Quot.sound]`.
3. `OeisA400044.d1_pairs_complement_bound`: `D <= countDiff S 1 + 2 * (complement D S).length`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
4. `OeisA400044.d1_exact_for_candidate`: Exact tightness at `d = 1`: `countDiff S 1 = g`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
5. `OeisA400044.witnesses_n2_n3_n4_ok`: Kernel-verified witnesses `[0, 1, 3]` (`n = 2, g = 1`), `[0, 1, 3, 5, 6]` (`n = 3, g = 2`), and `[0, 1, 2, 4, 5, 7, 9, 10]` (`n = 4, g = 4`).
   Axioms: none (`0` axioms).
6. `OeisA400044.no_g1_n3_ok`: Exhaustive kernel verification that no `1`-Golomb ruler of size `4` exists inside `{0, ..., 5}` (proving `a(3) = 2 = A006463(3)`).
   Axioms: none (`0` axioms).
7. `OeisA400044.a006463_values_ok`: Kernel-verified closed-form `A006463(n) = m * (m^2 + 3*r - 1) / 3` for `n = 2..10`: `[1, 2, 4, 6, 8, 11, 14, 17, 20]`.
   Axioms: none (`0` axioms).

## Docstring Note

The `.lean` file is kept byte-for-byte identical to the audited build. Header line 36 retains stale text `[1, 2, 4, 6, 8, 12, 16, 20, 24]`; the proved theorem `a006463_values_ok` accurately certifies `[1, 2, 4, 6, 8, 11, 14, 17, 20]`.

## Honest Scope

This formalization proves the exact complement-size invariant `|C| = n - 1`, exact `d = 1` tightness `countDiff S 1 = g`, exact witnesses for `(n, g) ∈ {(2, 1), (3, 2), (4, 4)}`, exhaustive `g = 1` exclusion at `n = 3`, and closed-form `A006463(2..10)`. The full equality `a(n) = A006463(n)` for all `n >= 2` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA400044.lean
shasum -a 256 -c SHA256SUMS.txt
```
