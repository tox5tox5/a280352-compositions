# Borysowicz's second conjecture on OEIS A280352, in Lean 4

[OEIS A280352](https://oeis.org/A280352) counts the compositions of `n` into a triangular number of parts:
`a(n) = Σ_{k≥1} C(n-1, k(k+1)/2 - 1)`. In February 2023 Jerzy R Borysowicz conjectured there:

> abs(b(n)-1) < 0.015, where b(n) = a(n)*sqrt(n)/2^(n-1), for n > 781; b(n) does not have a limit.

Both parts are true.

| Claim | Theorem in `OscMain.lean` |
|---|---|
| b(n) is within 0.015 of 1 for every `n > 781` | `Osc.conjecture_bound` |
| b(n) has no limit | `Osc.conjecture_no_limit` |

The reason is that `b(n)` oscillates like `1 - 2 e^{-π²/2} cos(2π √(n+5/4))`, and `2 e^{-π²/2} = 0.01438…`.
`Osc.main_est` proves this formula with an error of at most `0.00056` for `n > 45000`.
The proof is explained in [PROOF.md](PROOF.md).

## Files

- `OscCore.lean`: the definitions of `a` and `b`, a bound for binomial tails, and a checked algorithm for single values of `n`.
- `OscCheck0.lean` to `OscCheck15.lean`: the values `n = 782, …, 45181`, computed by the Lean kernel (`decide +kernel`).
- `OscAnalysis.lean`: the estimate for large `n`.
- `OscMain.lean`: the two theorems.

There is no `sorry` and no `native_decide`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check: `lake exe cache get`, then `lake build`. The sixteen `OscCheck` files take about a minute each and need a
lot of memory. If memory runs out, build a few of them at a time, for example `lake build OscCheck0 OscCheck1`.

## Prior work

Borysowicz's first conjecture on the same page, `a(n+1)/a(n) → 2`, was proved on
[Left to Solve](https://lefttosolve.com/p/oeis-a280352). It is not treated here.
We searched the web, arXiv, GitHub and the OEIS on 23 December 2026 and found no earlier proof of the second conjecture.
The method is standard: a local limit theorem and Poisson summation.

## Use of AI

The proofs and the Lean code were produced with the AI model Claude (Anthropic). The Lean kernel has checked them.
No mathematician has reviewed them yet.
