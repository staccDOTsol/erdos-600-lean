> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-600-lean

Standalone zero-Mathlib Lean 4.37.1 formalization proving exact monotonicity, `e(n, 1) = 1`, the handshaking lemma, even-degree rigidity via fixed-point-free involution, the universal upper bound `e(n, 2) <= n * floor((n - 1) / 2) + 1`, the complete-graph lower bound `K_{r+2}`, and exact small values for Erdos Problem #600 (edges in triangles).

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #600 (`google-deepmind/formal-conjectures`, `ErdosProblems/600.lean`) defines `e(n, r)` as the minimum number of edges such that every simple graph on `n` vertices with at least `e(n, r)` edges, each edge lying in at least one triangle, must contain an edge in at least `r` triangles.

Parts (i) and (ii) remain open (`e(n, r+1) - e(n, r) -> inf` and `e(n, r+1) / e(n, r) -> 1`); only the `o(n^2)` Ruzsa-Szemeredi upper bound is linked as a solved variant. This repository proves unconditionally in standalone Lean 4.37.1 (`import Init` only, zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`, standard axioms only):

- `Erdos600.erdos600_mono`: for all `n, e, r1, r2`, if `r1 <= r2` and `Erdos600Prop n e r2`, then `Erdos600Prop n e r1` (`0` axioms).
- `Erdos600.erdos600_e_one_exact`: for all `n >= 3`, `Erdos600Prop n 1 1` and `not Erdos600Prop n 0 1` (`e(n, 1) = 1`).
- `Erdos600.two_mul_edgeCount_eq_sumDeg`: exact handshaking lemma `2 * edgeCount G = sumDeg G`.
- `Erdos600.erdos600_linear_triangle_deg_bound`: for any simple graph `G` on `n` vertices where every edge lies in exact `1` triangle, every vertex has even degree (neighbors partitioned by a fixed-point-free involution) and `edgeCount G <= n * ((n - 1) / 2)`.
- `Erdos600.erdos600_two_upper_bound`: for all `n`, `Erdos600Prop n (n * ((n - 1) / 2) + 1) 2`.
- `Erdos600.erdos600_complete_graph_lower`: for all `r >= 1`, `K_{r+2}` satisfies `2 * edgeCount = (r + 2) * (r + 1)` and has every edge in exact `r` triangles, proving `not Erdos600Prop (r + 2) (edgeCount K_{r+2}) (r + 1)`.
- `Erdos600.erdos600_small_exact`: `Erdos600Prop 3 4 2`, `not Erdos600Prop 3 3 2` (`e(3, 2) = 4`), `Erdos600Prop 7 22 2` (`e(7, 2) <= 22`), and `not Erdos600Prop 5 6 2` (`e(5, 2) >= 7` via `bowtie5`).

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos600.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output (all 7/7 theorems):

- `Erdos600.erdos600_mono`: `0` axioms
- `Erdos600.erdos600_e_one_exact`: `[propext, Classical.choice, Quot.sound]`
- `Erdos600.two_mul_edgeCount_eq_sumDeg`: `[propext, Classical.choice, Quot.sound]`
- `Erdos600.erdos600_linear_triangle_deg_bound`: `[propext, Classical.choice, Quot.sound]`
- `Erdos600.erdos600_two_upper_bound`: `[propext, Classical.choice, Quot.sound]`
- `Erdos600.erdos600_complete_graph_lower`: `[propext, Classical.choice, Quot.sound]`
- `Erdos600.erdos600_small_exact`: `[propext, Classical.choice, Quot.sound]`

No `sorry`, no `native_decide`, no custom axioms, no Mathlib, and no warnings.

## License

MIT. See [LICENSE](LICENSE).
