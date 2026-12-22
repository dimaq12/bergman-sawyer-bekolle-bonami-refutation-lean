# A counterexample to a mixed weak-type estimate for the Bergman projection

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/counterexample_mixed_weak_type_bergman.pdf` by Dmitry Serikov.

## The question

J. Chen, Z. Nieraeth, C. B. Stockdale and N. A. Wagner (arXiv:2507.22363, Conjecture 1.6) conjectured, by analogy with Sawyer's conjecture for Muckenhoupt weights, that for `u ∈ B₁` and `v ∈ B_∞` on the upper half-plane `ℍ`

```
‖v⁻¹ P⁺(f v)‖_{L^{1,∞}(ℍ, uv)} ≲ C_{u,v} ‖f‖_{L¹(ℍ, uv)},
```

where `P⁺` is the positive Bergman operator and `C_{u,v}` depends on `[u]_{B₁}` and `[v]_{B_∞}`.

## Results

* `single_pair_fails`: there is a weight `σ ≥ 1`, bounded on every Carleson tent, with `[σ]_{B₁} ≤ 11/3` and `[σ]_{B_∞} ≤ 11/3`, such that for
  `u = v = σ` there is `f ∈ L¹(ℍ, σ²)` with `σ⁻¹ P⁺(f σ) ∉ L^{1,∞}(ℍ, σ²)`. The estimate for the Bergman projection `P` itself also fails
  with every finite constant. The formal negation of the statement for all `u ∈ B₁`, `v ∈ B_∞` is `not_mixedWeakTypeStatement`.
* `uniform_estimate_fails`: for every `n` there is a weight `σ`, bounded above and below, with the same bounds for the characteristics, for
  which the best constant is at least `n/(6π)`, for `P⁺` and for `P`. Hence no monotone function of the characteristics is an admissible
  constant, even for such weights (`no_monotone_constant`).
* `tower_not_bho`, `tower_tent_integrals`: which hypotheses of the known positive results fail for the example.

The first theorem contradicts the existence of a finite constant for a fixed pair of weights; the second contradicts only the dependence of the
constant on the characteristics, within a smaller class of weights. The conjecture concerns `P⁺`; the statements about `P` are additional.

## Relation to positive results

* Theorem 1.4 of arXiv:2507.22363 has hypotheses on the hyperbolic oscillation of the weights and hypotheses `v ∈ B_p(u)` or `u ∈ B₁(v)`. The example
  violates both kinds. It does not show that bounded hyperbolic oscillation is necessary in the presence of the other hypothesis.
* Theorem 1.8 of A. W. Green, C. B. Stockdale, B. Sweeting and N. A. Wagner (arXiv:2607.09642) proves the estimate on the unit disc for `u = v ∈ B₁` of
  bounded hyperbolic oscillation. For `u = v ∈ B₁` this condition cannot be omitted (so `B₁` is not sufficient in Problem 1.7 of arXiv:2607.09642 at `p = 1`);
  the transfer to the disc is explained in a remark of the paper and is not formalised.

Whether the estimate holds for `u ∈ B₁` and `v ∈ B_∞` of bounded hyperbolic oscillation, or for `u ≡ 1` and general `v ∈ B_∞`, is not treated.

## Scope

All theorems, propositions and lemmas of the paper are formalised, without hypotheses taken from the literature. The operators are defined by integrals over
`ℍ ⊂ ℂ` with the Lebesgue measure: `P⁺` with values in `[0, ∞]`, and `P` as a Bochner integral. For `f ∈ L¹(ℍ, uv)` with `u, v ≥ 1` the integral for `P(f v)`
converges absolutely at every point of `ℍ` (`integrableOn_mul_of_memL1`, `integrable_bergman`). The suprema in the characteristics run over all bounded
intervals of positive length, open, closed or half-open. A weight is locally integrable in the open half-plane and need not be integrable on
the tents; if it is not integrable on some tent, both characteristics are infinite (`charBinf_eq_top`, `charB1_eq_top`). For `B_∞` this is a
separate clause of the definition, because `∞⁻¹ * ∞ = 0` in `[0, ∞]`. The weight of the counterexample is integrable on every tent
(`lintegral_tent_lt_top`).

Not formalised: the remarks of the paper (a single function for `P`, the maximal operator, the unit disc) and the consequences for the classes `B_p(u)` and
`B₁(v)`.

## Modules

| Module | Content |
|---|---|
| `Definitions` | tents, characteristics, weights, norms, the operators, the statement of the estimate |
| `Weight` | the weights and the bound `11/3` |
| `Kernel` | the kernel, absolute convergence, the test functions |
| `LowerBound` | lower bounds for the weak norm |
| `Main` | the theorems |

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`python3 scripts/declaration_inventory.py` compares, by name, the declarations of the compiled environment (listed by
`scripts/EnvironmentInventory.lean`) with `AxiomAudit.lean` and with the names annotated in the paper.

`python3 scripts/verify_mixed_weak_type_example.py` needs numpy. It tests the constants of the paper in floating-point arithmetic and writes
`scripts/mixed_weak_type_example_verification.json`. It is not part of any proof.

## License

Apache-2.0.
