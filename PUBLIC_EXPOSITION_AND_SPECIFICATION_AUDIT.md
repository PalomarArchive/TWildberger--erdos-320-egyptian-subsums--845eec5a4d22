# Public Exposition and Specification Audit — Erdős Problem #320

**Problem:** Estimate $S(N)$, the number of distinct Egyptian fraction subsums
$$S(N) = \#\left\{\sum_{n \in A} \frac{1}{n} : A \subseteq \{1, \ldots, N\}\right\}.$$

**Target Specification:** `FormalConjectures/ErdosProblems/320.lean` in `google-deepmind/formal-conjectures` (Apache-2.0), mirrored verbatim in `Challenge.lean` and `Solution.lean` under `namespace Erdos320`.

**Author:** Tyler Wildberger (solo).

---

## 1. Exact Verbatim Specification (`namespace Erdos320`)

Every definition and theorem statement in `Solution.lean` matches `Challenge.lean` and upstream `FormalConjectures/ErdosProblems/320.lean` token-for-token:

```lean
namespace Erdos320

def S (N : ℕ) : ℕ :=
  #((Finset.Icc 1 N).powerset.image fun A : Finset ℕ ↦ ∑ n ∈ A, (1 : ℚ) / n)

noncomputable def depth (N : ℕ) : ℕ :=
  sInf {k : ℕ | log^[k] N < exp 1}

noncomputable def erdos_320.answer (N : ℕ) : ℝ :=
  N / log N * ∏ j ∈ Finset.Icc 3 (depth N), log^[j] N

theorem erdos_320 :
    (fun N : ℕ ↦ log (S N)) =Θ[atTop] erdos_320.answer

theorem erdos_320.variants.lower (N k : ℕ) (hk : 4 ≤ k) (hkN : ∀ i ≤ k, 3 / 2 ≤ log^[i] N) :
    N / log N * (2 * log 2 * (1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N) ≤
      log (S N)

end Erdos320
```

**Specification hygiene notes:**
- `depth N` is well-defined because iterated logarithms eventually drop below $e$ for every $N : \mathbb{N}$ (proved in `Basic.lean` via `rdepth` and `depth_eq_rdepth`).
- Because Mathlib's `Real.log` is total on $\mathbb{R}$, the hypothesis `hkN : ∀ i ≤ k, 3 / 2 ≤ log^[i] N` ensures all intermediate iterates are at least $3/2$ (equivalent to the classical domain condition $\log_k N \ge 3/2$).
- `=Θ[atTop]` is stock Mathlib `Asymptotics.IsTheta`, and `#(...)` is `Finset.card` under `open scoped Finset`.
- No `FormalConjecturesUtil`, external packages, `sorry`, `native_decide`, or custom axioms are used.

---

## 2. Proof Architecture

### Upper Bound (`Erdos320Proofs/UpperBound.lean`)
Follows Bleicher–Erdős (1976) and Thomas Bloom's induction on `erdosproblems.com/320`. Setting $s(x) = \log S(x)$, each subset $A \subseteq \{1, \ldots, N\}$ is split at its largest prime factor exceeding $x / \log x$:
- Elements supported on primes $\le x / \log x$ contribute sums whose denominators divide the smooth least common multiple $\operatorname{lcm}\{n \le x : P^+(n) \le x / \log x\}$, bounded by explicit Chebyshev estimates (`ChebyshevExplicit.lean`).
- Each prime $p \in (x / \log x, x]$ contributes a subset of $\{1, \ldots, \lfloor x / p \rfloor\}$, giving a factor of at most $S(\lfloor x / p \rfloor)$.
- Grouping by $m = \lfloor x / p \rfloor$ and applying summation by parts transfers the monotonicity of $s(m)$ onto $\pi(x / m)$, so elementary Chebyshev bounds ($\pi(y) \le C y / \log y$) suffice without invoking the Prime Number Theorem.

### Lower Bound (`Erdos320Proofs/LowerBound.lean` + Supporting Modules)
Formalizes Bettin–Grenié–Molteni–Sanna (2025, `arXiv:2509.10030`, Lemmas 1C–9C) unconditionally with shift parameter $c = 1/2$ ($h_1 = 1$, $h_{k+1} = e^{h_k} + 1/2$):
1. **Combinatorial core (`Basic.lean`):** Defines the Ulam-compatible set $\mathcal{U}$ (`inU`), proves $S(N) \ge 2^{|\mathcal{U} \cap [1, N]|}$ (`two_pow_UCard_le_S`), defines $g(m) = \operatorname{lcm}(1, \ldots, m) \sum_{j=1}^m 1/j$, proves compatibility for all prime powers $p^r > g(m)$, and verifies the 58-element initial list `U100List` inside $[1, 98]$.
2. **Explicit Chebyshev bounds (`ChebyshevExplicit.lean`):** Proves $\psi(x) \ge 0.92129 x - 8 \log x - 12$ for $x \ge 31$, Abel-boosted prime-counting bounds `pi_ge_of_theta_ge`, $\pi(x) \ge 0.92 x / \log x$ for $x \ge 10^8$, and high-precision rational bounds on $\log 2, \log 3, \log 5$.
3. **Self-contained effective PNT (`ZetaBounds.lean`, `EffectivePNT.lean`):** Proves $\pi(x) \ge x / \log x$ for all $x \ge \exp(10^{16} + 2)$ (`pi_ge_div_log_explicit`) via an explicit classical zero-free region and contour-shifted Perron formula, with zero external analytic-number-theory axioms.
4. **Prime certificate table (`PrimeCerts.lean`):** Certifies the first $1{,}492$ primes up to $12{,}497$ in 15 decidable chunks (`pChunk0`–`pChunk14`) without `native_decide` or `maxRecDepth` overrides, yielding `pi_ge_of_cert`.
5. **Integral recursion and bootstrap (`LowerBound.lean`):**
   - Establishes `lemma_6C_gen` using $B(v) = \exp(1.38 v + 97)/v$ (strictly increasing for all $v \ge 1$), giving $0.92 \, IG(\log(z - 1/2)) \le G(z)$ for $z \ge 6.5$ and $IG(\log(z - 1/2)) \le G(z)$ for $z \ge 40$.
   - Bootstraps $G(z) \ge 2$ on $[1, \infty)$ via `U100List` ($[15, 132]$), `PrimeCerts` ($u_4/u_5$ on $[132, 12497]$), Chebyshev piecewise lower bounds ($ms_5, ms_9, ms_{13}$ on $[12497, \infty)$), and an infimum-contradiction induction for $z \ge 6.5$.
   - Proves $2(w \log w - w + 1) \le IG(w)$ for all $w \ge \log 39.5$ via a 3-piece linear lower bound on $IG$ over $[1.70, 6.5]$, elementary antiderivatives `FLin` over $[6.5, s_1]$, $[s_1, s_2]$, and $[s_2, 40]$ (with $s_1 = \log 10^5 + 1/2$ and $s_2 = \log 10^8 + 1/2$), and $G(t) \ge 2 \log t$ for $t \ge 40$.
   - Proves Lemmas 7C ($2 T_k(z) \le G(z)$ for $k \ge 2$), 9C ($a_2 = 1$, $a_3 = 1.37$), and 8C ($a_k \le 1.49 < 3/2$ for all $k \ge 4$), yielding `erdos_320_variants_lower`.

### Asymptotic Assembly (`Erdos320Proofs.lean`, `Solution.lean`)
Combines `erdos_320_upper` with `erdos_320_variants_lower` specialized at $k = \operatorname{depth}(N) - 1$ (where $1 - \frac{3/2}{\log_k N} \ge 1 - \frac{3}{2e} > 0.44$ and $\log_{\operatorname{depth}(N)} N < e$) to conclude `Erdos320.erdos_320`.

---

## 3. Verification & Hygiene Checklist

| Gate | Requirement |
| :--- | :--- |
| `lake build` | `0` errors, `0` warnings outside `Challenge.lean` (two intentional `sorry`s in `Challenge.lean` only). |
| `Audit.lean` | `collectAxioms` confirms both theorems use only `{propext, Classical.choice, Quot.sound}`; exact prefix equality between `Challenge.lean` and `Solution.lean`. |
| `scripts/check-lean-sources.py` | Every `.lean` starts with `module`, valid UTF-8, regular file, $\le 10{,}000$ lines. |
| `scripts/validate-formalization.rb` | `formalization.yaml` conforms to schema `v0.4`, `Apache-2.0`, zero `TEMPLATE` sentinels. |
| `lake env leanchecker --fresh Solution` | Independent fresh-environment kernel replay of `Solution` succeeds. |
| Source hygiene | `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` `admit`, `0` custom `axiom` declarations, `0` leaked paths/secrets. |

*(Exact final run logs are recorded in `HANDOFF.md` upon completion of the verification gates.)*
