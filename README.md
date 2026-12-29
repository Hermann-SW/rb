# rb — Reciprocal Binomial Double Series in Lean 4

This Lean 4 repository proves the reciprocal binomial double-series identity:

$$\sum_{j=0}^{\infty} \sum_{i=0}^{\infty} \frac{1}{\binom{i + j + 4}{j + 2}} = \frac{3}{2}$$

(equivalently, $\sum_{k=2}^{\infty} \sum_{n=k+2}^{\infty} \binom{n}{k}^{-1} = \frac{3}{2}$), via two telescoping steps:

1. **Inner sum:** For every $j \in \mathbb{N}$,
   $$\sum_{i=0}^{\infty} \frac{1}{\binom{i + j + 4}{j + 2}} = \frac{2}{(j + 1)(j + 3)}$$
2. **Outer sum:**
   $$\sum_{j=0}^{\infty} \frac{2}{(j + 1)(j + 3)} = \frac{3}{2}$$

## Proofs

The root module [Rb.lean](Rb.lean) imports two independent formalizations:

### 1. Classical proof over `ℝ` — [Rb/ReciprocalBinomial.lean](Rb/ReciprocalBinomial.lean)
- Uses Mathlib's real numbers (`ℝ`), finite sums (`Finset.sum`), topological limits (`Filter.Tendsto`), and infinite sums (`HasSum`, `∑'`).
- Proves `inner_sum_choose` and the main theorem `outer_sum`:
  ```lean
  theorem outer_sum :
      (∑' j : ℕ, ∑' i : ℕ, (((i + j + 4).choose (j + 2) : ℝ)⁻¹)) = 3 / 2
  ```
- Concise (~150 lines) and uses standard Mathlib tactics (`ring`, `field_simp`, `linarith`, `omega`, `positivity`).
- Depends on axioms: `[propext, Classical.choice, Quot.sound]`.

### 2. Constructive proof (`propext` only) — [Rb/ReciprocalBinomialConstructive.lean](Rb/ReciprocalBinomialConstructive.lean)
- Eliminates `Classical.choice` (and `Quot.sound`), which are built into Mathlib's `∑'`, `ℝ`, Lean core's `Rat.add`, and several classical tactics/lemmas.
- Defines exact positive-denominator fractions `Frac` (`num : ℤ`, `den : ℕ`, `0 < den`) with cross-multiplication equivalence `≈`, recursive partial sums `partialSum`, and the standard $\varepsilon\text{-}N$ definition of series convergence `HasSeriesSum` (equivalent to convergence in $\mathbb{R}$ since every term, partial sum, and limit is rational and $\mathbb{Q}$ is dense in $\mathbb{R}$).
- Gives explicit constructive moduli of convergence ($N_0 = (j + 2)\,\varepsilon.\mathrm{den} + 1$ for the inner sum and $N_0 = 2\,\varepsilon.\mathrm{den}$ for the outer sum) and proves both existence/evaluation (`outer_sum`) and constructive uniqueness of the limit (`outer_sum_unique`), replacing the classical `∑'` choice operator.
- Depends only on: `[propext]`.

## Comparison

| Aspect | [Rb/ReciprocalBinomial.lean](Rb/ReciprocalBinomial.lean) | [Rb/ReciprocalBinomialConstructive.lean](Rb/ReciprocalBinomialConstructive.lean) |
| --- | --- | --- |
| Number system | Mathlib `ℝ` | Custom exact fractions `Frac` (`ℤ / ℕ⁺`) |
| Infinite sum definition | Mathlib `HasSum` / `∑'` (`tsum`) | Explicit $\varepsilon\text{-}N$ `HasSeriesSum` + uniqueness |
| Partial sums | `Finset.sum` | Recursive `partialSum` |
| Main theorem(s) | `outer_sum` | `ReciprocalBinomialConstructive.outer_sum`, `outer_sum_unique` |
| Axiom dependencies | `propext`, `Classical.choice`, `Quot.sound` | **`propext` only** |

## Building

Configured in [lakefile.toml](lakefile.toml) with toolchain [lean-toolchain](lean-toolchain):

```bash
lake exe cache get
lake build
```
