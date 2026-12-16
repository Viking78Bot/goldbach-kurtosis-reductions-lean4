# Truncated Eratosthenes Pre-Sieves, Primorial Totient Polarization, Bilinear Sieve Duality, and Hardy–Littlewood Fourth-Moment Kurtosis Reductions for Binary Goldbach

**Author:** Dmitriy Shultsev  
**MSC 2020:** 11P32 (Goldbach-type theorems), 11N36 (Applications of sieve methods), 11P55 (Applications of the Hardy–Littlewood method)  
**Formal Verification:** Lean 4 (`v4.36.0` module system, Mathlib `v4.36.0`), `45` machine-checked theorems (`0 sorry`, `0` custom axioms), verified with `lake comparator` (`Lean`, `NanoDa`, `con-ron`).

## Abstract

We develop a machine-checked Lean 4 framework of unconditional structural exclusions, sieve-duality identities, circle-method conductor pinches, and concrete moment-kurtosis reductions for the Binary Goldbach representation count

$$R_{\mathrm{gb}}(m) = \#\{p \in [2, 2m - 2] : p \text{ prime and } 2m - p \text{ prime}\}.$$

Six flagship theorems (`Challenge.lean` Theorems 1.1–1.6, backed by 38 chapter theorems in `Ch1`–`Ch5`) are established unconditionally over standard Mathlib primitives:
1. Inside the fourth-root interval $q \in (B, B^2)$ ($B^2 < 2n$), existence of a prime pair $p + q = 2n$ is equivalent to existence of a $B$-rough shift $q$ with prime partner $2n - q$, eliminating the Selberg parity barrier on the short variable; any hypothetical counterexample $2n < (H + 1)^3$ forces composite midpoint $n$, small prime divisors $\le B$ on $(2n - B^2, 2n - B)$, and exact $\Omega = 2$ rough semiprime structure $2n - q = u v$ ($u, v > H$) with strict divisor injectivity across spans $\le H$.
2. Modulo-$6$ residue polarization forces $u \equiv v \pmod 6$ when $u v \equiv 1 \pmod 6$ and $u \not\equiv v \pmod 6$ when $u v \equiv 5 \pmod 6$, triggering deterministic modulo-$3$ annihilation at neighbor translations $(+2, -4)$ and $(-2, +4)$ together with complete $(u, v)$ divisor destruction on $u v \pm h$ ($0 < h < \min(u, v)$).
3. At the cube-root threshold $\theta = 1$ ($s = 3$), the Jurkat–Richert (1965) linear-sieve lower constant $(3/e^\gamma)(2 e^\gamma \ln 2 / 3) = 2 \ln 2$ equals the one-dimensional semiprime upper constant identically, whereas the true Buchstab excess $(1 - \ln 2) > 0$ is strictly positive, and reversing bilinear upper-sieve roles from $p = 2N - u v$ onto $v = (2N - p)/u$ yields the exact positive difference $I_B(t, \theta) - I_A(t, \theta) = 2(1 - \theta)/[\theta(\theta - t)(1 - t)] > 0$ for $0 < t < \theta < 1$.
4. Under $2 Q_0 < H$, wide Farey major arcs $| \alpha - a/q | \le 1/(q H)$ ($q \le Q_0$) are pairwise disjoint, pinching surviving Dirichlet conductors into $Q_0 < q < H$, while De la Vallée Poussin and fourth-power kernels force $\cos(2\theta) \ge 1 - 4\varepsilon + 2\varepsilon^2$ whenever $\cos\theta \le -1 + \varepsilon$.
5. Binding the concrete counter $R_{\mathrm{gb}}(m)$, every exceptional $m \in E_{\mathrm{zero}}(Oct)$ forces normalized Hardy–Littlewood error $\eta(m) = -1$ ($\eta^2 = \eta^4 = 1$), yielding Chebyshev–Parseval bounds $|E_{\mathrm{zero}}| \le M_2, M_4$, the Cauchy–Schwarz fourth-moment kurtosis floor $M_2^2 \le |Oct| \cdot M_4$, and full-octave closure $K_{\mathrm{kurt}} M_2^2 < |Oct| \implies E_{\mathrm{zero}} = \emptyset$ without restricting to sparse residual subsets.
6. Combining exact linear-scale cancellation $(X/2)(c_{\min} L^2 / X) = (c_{\min}/2) L^2$ in the Montgomery–Vaughan (1975) minor-arc $L^2$ envelope with $(z/2 + 1)^2 \le e^z$ yields the limit-free algebraic criterion $A_0 L^2 \exp(-\kappa y / L^2) < 4 A_0 L^6 / (\kappa^2 y^2) \le 1$.

Finally, Theorem 1.7 formalizes an explicit four-pillar disjunctive conditional reduction to the exact `GoldbachConjecture.goldbach` signature of `google-deepmind/formal-conjectures`.

## References

- G. H. Hardy and J. E. Littlewood, *Some problems of 'Partitio numerorum'; III: On the expression of a number as a sum of primes*, Acta Math. **44** (1923), 1–70.
- W. B. Jurkat and H.-E. Richert, *An introduction to linearizable sieve problems*, Acta Arith. **11** (1965), 217–240.
- J. R. Chen, *On the representation of a larger even integer as the sum of a prime and the product of at most two primes*, Sci. Sinica **16** (1973), 157–176.
- H. L. Montgomery and R. C. Vaughan, *The exceptional set in Goldbach's problem*, Acta Arith. **27** (1975), 353–370.
- J. Brüdern and A. Perelli, *Exponential sums of additive problems and Goldbach's problem in short intervals*, Proc. London Math. Soc. (1998).
- T. Oliveira e Silva, S. Herzog, and S. Pardi, *Empirical verification of the even Goldbach conjecture and computation of prime gaps up to $4 \cdot 10^{18}$*, Math. Comp. **83** (2014), 2033–2060.
