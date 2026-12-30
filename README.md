# Erdős Problem 390: Asymptotic Order of $f(n) - 2n$

## 1. Overview

This repository provides a complete, self-contained Lean 4 formalization of the theorem of Erdős, Guy, and Selfridge (1982) stating that

$$f(n) - 2n = \Theta\!\left(\frac{n}{\log n}\right),$$

where $f(n)$ is the smallest positive integer $m$ such that $n!$ can be written as a product of distinct integers in $(n, m]$.

The formalized declaration matches `Erdos390.erdos_390.variants.theta` in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/390.lean`) at commit `384a0d0e79b08027ae992a3feda8fa75c794806a`.

## 2. Target Statement

In `Challenge.lean` (and proved in `Solution.lean`):

```lean
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧
    n < g 0 ∧ g (k - 1) = m ∧ ∏ i < k, g i = n !}

theorem erdos_390.variants.theta :
    (fun n => f n - 2 * n : ℕ → ℝ) =Θ[atTop] (fun n => n / log (n : ℝ))
```

## 3. Alignment Status

| Declaration | Upstream Reference | Status |
|---|---|---|
| `Erdos390.erdos_390.variants.theta` | `FormalConjectures/ErdosProblems/390.lean` @ `384a0d0e79b08027ae992a3feda8fa75c794806a` | **EXACT** |

`Challenge.lean` preserves the exact definitions and theorem statement from upstream with `sorry` strictly in the proof position for comparator verification.

## 4. Proof Overview

The proof follows the Erdős–Guy–Selfridge (1982) construction using the Prime Number Theorem (`Nat.isEquivalent_primeCounting` from Mathlib) and $p$-adic valuation bounds for central binomial coefficients and factorials:

- **Upper bound ($f(n) - 2n \le 40 \cdot n / \log n$ eventually):**
  We write $n! = \binom{2n}{n}^{-1} \prod_{x=n+1}^{2n} x$. Each odd prime power $p^{v_p(\binom{2n}{n})}$ is either already in $(n, 2n]$ or shifted into $(n, 2n]$ by multiplying by a power of $2$. This yields a set $A_0 \subseteq (n, 2n]$ with product $2^{m'} n!$. Selecting $m'$ distinct elements of $A_0$ and doubling them into $(2n, 2n + 2(m' + |D|)]$ produces distinct factors in $(n, 2n + 2(m' + |D|)]$ whose product is exactly $n!$. Splitting the shifted odd prime powers at $p^2 \le 2n$ and grouping larger primes by their shift exponent $j$ bounds $m' \le 13 n / \log n$ and $|D| \le 6 n / \log n$, while primes in $(n/2, 2n/3]$ ensure $v_2(\binom{2n}{n}) \le m'$.

- **Lower bound ($f(n) - 2n \ge \frac{1}{15} \cdot n / \log n$ eventually):**
  Given a representation $A \subseteq (n, m]$ with $\prod_{a \in A} a = n!$, set $B = (n, m] \setminus A$, so $(\prod_{b \in B} b)(n!)^2 = m!$. Every prime $p \in (n/2, \mathrm{hi}]$ with $3\cdot \mathrm{hi} \le m < 5(\lfloor n/2 \rfloor + 1)$ divides some $b \in B$ of the form $2p$, $3p$, or $4p$, giving $\pi(\mathrm{hi}) - \pi(n/2) \le v_2(\prod B) + v_3(\prod B)$. Both the case $m \ge 2n$ (with $d = m - 2n < \frac{1}{15} n / \log n$) and the case $m < 2n$ (using $\binom{2n}{n} \le 4^n$) contradict the PNT lower bound on primes in $(n/2, 2n/3]$ and $(n/2, 3n/5]$, respectively.

## 5. Sources & References

1. Paul Erdős, Richard K. Guy, and John L. Selfridge, *Another property of the factorial* (Theorem 3), *Utilitas Mathematica* **21A** (1982), 185–202. [PDF](https://www.renyi.hu/~p_erdos/1982-01.pdf)
2. Erdős Problems, Problem #390: [https://www.erdosproblems.com/390](https://www.erdosproblems.com/390)
3. DeepMind `formal-conjectures`: [`FormalConjectures/ErdosProblems/390.lean`](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/390.lean)

## 6. Verification Status

- Lean toolchain: `leanprover/lean4:v4.36.0`
- Mathlib revision: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- `lake build Challenge Solution`: **0 errors**, **0 warnings** in `Solution.lean` (`Challenge.lean` intentionally retains `sorry` for comparator verification)
- `sorry` / `admit` / `native_decide` count in `Solution.lean`: **0**
- Verified axioms for `Erdos390.erdos_390.variants.theta`:
  `[propext, Classical.choice, Quot.sound]`

## 7. Repository Layout

- `Challenge.lean` — target definition `Erdos390.f` and theorem statement `Erdos390.erdos_390.variants.theta`
- `Solution.lean` — complete Lean 4 proof (0 `sorry`, 0 warnings)
- `comparator.json` — Palomar comparator configuration (`definition_names: []`)
- `formalization.yaml` — v0.4 metadata manifest
- `lakefile.toml` / `lake-manifest.json` — Lake build configuration
- `LICENSE` — Apache-2.0

## 8. Building & Reproducing

```bash
lake build Challenge Solution
```

To verify axioms:

```bash
lake env lean --stdin << 'EOF'
import Solution
#print axioms Erdos390.erdos_390.variants.theta
EOF
```

## 9. Scope & Limitations

This repository formalizes only the asymptotic order statement `Erdos390.erdos_390.variants.theta` ($f(n) - 2n = \Theta(n / \log n)$). It does not formalize the sharper constant-factor conjectures for $f(n) - 2n$ mentioned on the Erdős Problems page. No independent human review of the mathematical proof is claimed beyond mechanical verification in Lean 4.

## 10. Author, Maintainer & AI Disclosure

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

- **Author / Maintainer:** 洪浩淼 (Hong Haomiao) / `dumbjack`

## 11. License

Licensed under the Apache License, Version 2.0. See `LICENSE` for details.
