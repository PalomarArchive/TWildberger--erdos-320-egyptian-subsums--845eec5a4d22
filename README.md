# Erdős Problem #320: Distinct Egyptian Fraction Subsums — Lean 4.36.0 Formalization

Unconditional, `sorry`-free, `native_decide`-free, custom-axiom-free **Lean `v4.36.0`** (stock Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Palomar `v0.4`) formalization of **Erdős Problem #320**, aligned token-for-token with `FormalConjectures/ErdosProblems/320.lean` in `google-deepmind/formal-conjectures`.

---

## 1. Main Machine-Checked Theorems (`Solution.lean`)

All public definitions (`Erdos320.S`, `Erdos320.depth`, `Erdos320.erdos_320.answer`) match `FormalConjectures/ErdosProblems/320.lean` verbatim:

| Theorem in `Solution.lean` | Mathematical Result | Axiom Footprint |
| :--- | :--- | :--- |
| `Erdos320.erdos_320` | $\log S(N) = \Theta\!\left(\frac{N}{\log N} \prod_{j=3}^{\operatorname{depth}(N)} \log_j N\right)$ as $N \to \infty$ (BGMS25 lower bound + Bleicher–Erdős 1976 / Bloom upper bound). | `[propext, Classical.choice, Quot.sound]` |
| `Erdos320.erdos_320.variants.lower` | **Bettin–Grenié–Molteni–Sanna (2025, `arXiv:2509.10030`):** for all $k \ge 4$ with $\forall i \le k,\, \log_i N \ge 3/2$, $\log S(N) \ge \frac{N}{\log N} \cdot 2 \log 2 \left(1 - \frac{3/2}{\log_k N}\right) \prod_{i=3}^{k} \log_i N$. | `[propext, Classical.choice, Quot.sound]` |

---

## 2. Package Architecture

- `Challenge.lean`: Frozen specification matching `FormalConjectures/ErdosProblems/320.lean`.
- `Erdos320Proofs/Basic.lean`: Definitions (`S`, `depth`, `answer`), iterated logarithms, `expTower`, `inU`, `UCard`, `gVal`, compatibility lemmas, and `U100List`.
- `Erdos320Proofs/ChebyshevExplicit.lean`: Explicit Chebyshev lower bounds (`ψ x ≥ 0.92129 x - 8 log x - 12`), Abel-boosted `pi_ge_of_theta_ge`, and high-precision rational bounds for `log 2`, `log 3`, `log 5`.
- `Erdos320Proofs/UpperBound.lean`: Bleicher–Erdős (1976) + Bloom summation-by-parts upper bound (`erdos_320_upper`).
- `Erdos320Proofs/ZetaBounds.lean`: Explicit zero-free region and logarithmic-derivative bounds for $\zeta(s)$.
- `Erdos320Proofs/EffectivePNT.lean`: Self-contained contour-shifted Perron effective Prime Number Theorem proving $\pi(x) \ge x / \log x$ for all $x \ge \exp(10^{16} + 2)$.
- `Erdos320Proofs/PrimeCerts.lean`: 15-chunk decidable certificate table for the first $1{,}492$ primes up to $12{,}497$ (`0` `native_decide`).
- `Erdos320Proofs/LowerBound.lean`: BGMS25 Lemmas 6C–9C (`c = 1/2`), small-$x$ bootstrap on $[1, 40]$, and `erdos_320_variants_lower`.
- `Erdos320Proofs.lean`: Combines `UpperBound` and `LowerBound` into `erdos_320_isTheta`.
- `Solution.lean`: Exports `Erdos320.erdos_320` and `Erdos320.erdos_320.variants.lower` against the verbatim `Challenge.lean` prefix.
- `Audit.lean`: Compile-time axiom and specification-prefix audit.
- `comparator.json` & `formalization.yaml`: Palomar `v0.4` manifest and metadata.
- `PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md`: Mathematical exposition and specification audit.

---

## 3. Build & Verification

```bash
LEAN_NUM_THREADS=2 lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Solution
```
