# Improved Upper Bounds on $C_{100} = m_\Delta(\mathbb{R}^2)$ (Planar Unit-Equilateral-Triangle-Avoiding Sets)

[![CI](https://github.com/lluiseriksson/unit-equilateral-density-c100-lean-c60/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/unit-equilateral-density-c100-lean-c60/actions/workflows/ci.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Canonical AIRR Record:** [`ARR-2026-3DXW796HVF92ZBVF`](https://airr.science/papers/ARR-2026-3DXW796HVF92ZBVF/)  
**License:** MIT

## Headline Certified Results

Every Lebesgue-measurable subset $E \subset \mathbb{R}^2$ containing no three points at pairwise Euclidean distance $1$ has upper Banach density $d^*(E)$ satisfying:

| Configuration | Vertices | Unit Triangles | Admissible Masks | Nonzero Terms | Zero-Sum Classes ($\ge 3$) | Certified Upper Bound |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| $P_{14}$ (`[CDMVZ2026]`, pure) | 14 | 6 | 9,664 | --- | --- | $9/16 = 0.562500$ |
| $P_{18}$ (`[RoeTriangle2026]`, Fourier\*) | 18 | 13 | 88,830 | 4,933 | --- | $554087/1000000 = 0.554087^*$ |
| **$P_{20}$ (this work, companion)** | **20** | **18** | **249,004** | **16,978** | **6,639** | **$553351/1000000 = 0.553351$** |
| **$P_{21}$ (this work, headline)** | **21** | **20** | **435,768** | **25,968** | **10,277** | **$552757/1000000 = 0.552757$** |

- Closes **15.6%** of the remaining gap between the peer-reviewed record $9/16 = 0.5625$ and the Erdős–Graham–Montgomery–Rothschild–Spencer–Straus lower bound $1/2 = 0.5000$.
- Strictly improves the unrefereed 18-point Fourier bound $554087/1000000 = 0.554087^*$ by **$0.001330$**.
- Proves an elementary tightened Bessel ODE-energy tail $|J_0(x)| < \sqrt{3/(4x)}$ for $x \ge 1$ ($E(1) < 3/4$), halving the frequency verification horizon from $T = 512$ to $T = 256$.

## Triple-Independent Verification Suite

1. **Verifier A (`verify_zero_float.py`):** AST-audited zero-float Python standard library (`0` floats, `0` third-party libraries). Exact $\mathbb{Q}(\sqrt{33})$ Heron collinearity + canonical ordered-frame signatures, exact integer SOS-DP (Fast Zeta Transform), exact $E(1) < 3/4$ tail proof, and 128-bit degree-20 Bessel Taylor recurrence + adaptive dyadic secant bisection on $[0, 256]$ (`931` intervals for $P_{20}$, `954` for $P_{21}$).
2. **Verifier B (`verify_independent.py`):** Algorithmically disjoint AST-audited zero-float Python stdlib cross-check. Independent $\mathbb{Q}(\sqrt{3},\sqrt{11})$ complex-norm algebra, explicit distance-preserving congruence bijections (`10,129` on $P_{20}$, `15,460` on $P_{21}$), independent active-term recursive DFS (no SOS-DP), and 160-bit degree-24 midpoint Taylor-1 certification (`930` intervals for $P_{20}$, `955` for $P_{21}$).
3. **Lean 4.31.0 Kernel Proof (`lean/C100/`):** Zero-dependency `Init`-only formalization (**0 `sorry`, 0 `Classical.choice`, 0 `native_decide`, 0 Mathlib**) kernel-verifying $\mathbb{Q}(\sqrt{33})$ algebra, all 18 unit vectors in $[-4,4]^4 \subset \mathbb{Z}[\omega,\eta]$, exhaustive unit-triangle enumeration over all $\binom{20}{3}=1140$ and $\binom{21}{3}=1330$ triples, singleton sums $K$, distance-bucketed pair weights $w_r$, $E(1)<3/4$, tail cutoff $k \ge 256$, and the universal quadratic Bochner bridge theorem yielding both rational bounds.

## Reproduction

```bash
python3 verify_zero_float.py certificates/cert_p20.json
python3 verify_independent.py certificates/cert_p20.json
python3 verify_zero_float.py certificates/cert_p21.json
python3 verify_independent.py certificates/cert_p21.json
cd lean && lake build && lake env lean C100/AuditAxioms.lean
```
