# Heterogeneous Majorization, Self-Elasticity Decoupling, and Multi-Good Supply-Shock Welfare Bands in CES Fisher Markets

## Setting and Definitions

Fix integers $n, m \ge 2$ and a profile of buyer-specific complementary elasticities of substitution $\sigma = (\sigma_1, \dots, \sigma_n) \in (0, 1)^n$. Set
$$
k := \min(n, m) \ge 2,
$$
and for each buyer $u \in [n] := \{1, \dots, n\}$, set
$$
\rho_u := 1 - \frac{1}{\sigma_u} < 0, \qquad
r_u := \frac{1 - \sigma_u}{\sigma_u} > 0
\qquad \left(\text{so } 1 + r_u = \frac{1}{\sigma_u}\right).
$$

A **heterogeneous complementary CES Fisher market** with $n$ buyers and $m$ divisible goods is specified by:
- strictly positive buyer budgets $B = (B_1, \dots, B_n) \in \mathbb{R}_{++}^n$,
- strictly positive good supplies $s = (s_1, \dots, s_m) \in \mathbb{R}_{++}^m$, and
- strictly positive utility weights $a = (a_{ij})_{1 \le i \le n,\, 1 \le j \le m} \in \mathbb{R}_{++}^{n \times m}$.

At any strictly positive price vector $p = (p_1, \dots, p_m) \in \mathbb{R}_{++}^m$, each buyer $i \in [n]$ chooses a consumption bundle $x_i = (x_{i1}, \dots, x_{im}) \in \mathbb{R}_{\ge 0}^m$ maximizing the constant-elasticity-of-substitution (CES) utility
$$
u_i(x_i) := \begin{cases}
\displaystyle\left(\sum_{j=1}^m a_{ij} x_{ij}^{\rho_i}\right)^{1/\rho_i} & \text{if } x_{ij} > 0 \text{ for all } j \in [m], \\
0 & \text{otherwise},
\end{cases}
$$
subject to the budget constraint $\sum_{j=1}^m p_j x_{ij} \le B_i$; let $x_i^*(p) \in \mathbb{R}_{++}^m$ denote buyer $i$'s unique maximizer. For every $(B, s, a) \in \mathbb{R}_{++}^n \times \mathbb{R}_{++}^m \times \mathbb{R}_{++}^{n \times m}$, there is a unique market-clearing price vector $p^*(s) \in \mathbb{R}_{++}^m$ satisfying
$$
\sum_{i=1}^n x_{ij}^*\bigl(p^*(s)\bigr) = s_j \qquad \text{for all } j \in [m],
$$
and $s \mapsto p^*(s)$ depends smoothly on $s \in \mathbb{R}_{++}^m$.

Denote buyer $i$'s equilibrium indirect utility and the welfare-elasticity matrix (holding $B$ and $a$ fixed) by
$$
V_i(s) := u_i\bigl(x_i^*(p^*(s))\bigr) > 0, \qquad
M_{ij}(s) := \frac{\partial \ln V_i(s)}{\partial \ln s_j} \quad (i \in [n],\; j \in [m]).
$$
Write $M_{i, \cdot}(s) := (M_{i1}(s), \dots, M_{im}(s)) \in \mathbb{R}^m$, $\|M_{i, \cdot}(s)\|_1 := \sum_{j=1}^m |M_{ij}(s)|$, and let $M_{i, (1)}(s) \ge M_{i, (2)}(s) \ge \dots \ge M_{i, (m)}(s)$ denote the nonincreasing rearrangement of $M_{i, \cdot}(s)$.

For any supply-multiplier vector $g = (g_1, \dots, g_m) \in \mathbb{R}_{++}^m$, let $g \odot s := (g_1 s_1, \dots, g_m s_m) \in \mathbb{R}_{++}^m$ denote the coordinatewise-shocked supply vector (holding $B$ and $a$ fixed), and let $g_{(1)} \le g_{(2)} \le \dots \le g_{(m)}$ denote the nondecreasing order statistics of $g$. A **bounded-dispersion shock** with fixed bounds $0 < g_{\min} < g_{\max}$ is any $g \in \mathbb{R}_{++}^m$ satisfying $g_{\min} \le g_j \le g_{\max}$ for all $j \in [m]$. For any subset $S \subseteq [m]$ and scalar $g > 0$, let $s^{(S, g)} \in \mathbb{R}_{++}^m$ denote the subset-shocked supply vector obtained by multiplying $s_j$ by $g$ for all $j \in S$ and leaving $s_\ell$ unchanged for all $\ell \notin S$.

For each buyer $i \in [n]$, let
$$
r_{(1)}^{(-i)} \ge r_{(2)}^{(-i)} \ge \dots \ge r_{(n-1)}^{(-i)} > 0
$$
be the nonincreasing rearrangement of $\{r_u : u \in [n] \setminus \{i\}\}$. Define the $k$ **buyer-$i$ heterogeneous cascade magnitudes**
$$
c_d^{(i)}(k, \sigma) := \begin{cases}
\displaystyle\left(\prod_{t=1}^d r_{(t)}^{(-i)}\right)\bigl(1 + r_{(d+1)}^{(-i)}\bigr) & \text{if } 0 \le d \le k - 2, \\[10pt]
\displaystyle\prod_{t=1}^{k-1} r_{(t)}^{(-i)} & \text{if } d = k - 1,
\end{cases}
$$
with the empty product at $d = 0$ equal to $1$ (so $c_0^{(i)}(k, \sigma) = 1 + r_{(1)}^{(-i)} = 1 / \min_{u \neq i} \sigma_u$). Let
$$
w^{(n, m; i)}(\sigma) = \bigl(w_1^{*(i)}, w_2^{*(i)}, \dots, w_m^{*(i)}\bigr) \in \mathbb{R}^m
$$
be the nonincreasing rearrangement ($w_1^{*(i)} \ge w_2^{*(i)} \ge \dots \ge w_m^{*(i)}$) of the $m$-element multiset consisting of the $k$ signed values $(-1)^d c_d^{(i)}(k, \sigma)$ ($0 \le d \le k - 1$) padded with $m - k$ zeros, and define
$$
L_k^{(i)}(\sigma) := \sum_{t=1}^{k-1} \prod_{u=1}^t r_{(u)}^{(-i)}.
$$

For an infinite sequence of buyer elasticities $(\sigma_u)_{u \ge 1}$ in $(0, 1)$ with $r_u := (1 - \sigma_u)/\sigma_u > 0$, for each integer $n \ge 2$ let $\sigma^{(n)} := (\sigma_1, \dots, \sigma_n) \in (0, 1)^n$ and let $r_{(1)}^{(n)} \ge r_{(2)}^{(n)} \ge \dots \ge r_{(n)}^{(n)} > 0$ be the nonincreasing rearrangement of $(r_1, \dots, r_n)$.

---

## Theorem 1 (Strict Heterogeneous Majorization, Self-Elasticity Decoupling, and Simultaneous Attainment)

For every $n, m \ge 2$, every $\sigma \in (0, 1)^n$, every strictly positive heterogeneous CES Fisher market $(B, s, a) \in \mathbb{R}_{++}^n \times \mathbb{R}_{++}^m \times \mathbb{R}_{++}^{n \times m}$, and every buyer $i \in [n]$:

1. **Strict Hardy–Littlewood–Pólya Majorization and Self-Elasticity Decoupling.** The elasticity row $M_{i, \cdot}(s)$ satisfies
   $$
   \sum_{j=1}^m M_{ij}(s) = \sum_{t=1}^m w_t^{*(i)} = 1
   \qquad \text{and} \qquad
   \sum_{t=1}^q M_{i, (t)}(s) < \sum_{t=1}^q w_t^{*(i)}
   \quad \text{for every } q \in \{1, \dots, m - 1\}.
   $$
   In particular, the majorizing vector $w^{(n, m; i)}(\sigma)$ is completely independent of buyer $i$'s own elasticity $\sigma_i$, and
   $$
   \|M_{i, \cdot}(s)\|_1 < 1 + 2 L_k^{(i)}(\sigma).
   $$

2. **Simultaneous Attainment and Exact $\ell_1$ Supremum.** There exists a sequence of strictly positive markets $(B^{(\nu)}, s^{(\nu)}, a^{(\nu)}) \in \mathbb{R}_{++}^n \times \mathbb{R}_{++}^m \times \mathbb{R}_{++}^{n \times m}$ along which the sorted elasticity row $\bigl(M_{i, (1)}(s^{(\nu)}), \dots, M_{i, (m)}(s^{(\nu)})\bigr)$ converges to $w^{(n, m; i)}(\sigma)$ as $\nu \to \infty$. Consequently,
   $$
   \sup_{(B, s, a) \in \mathbb{R}_{++}^n \times \mathbb{R}_{++}^m \times \mathbb{R}_{++}^{n \times m}} \|M_{i, \cdot}(s)\|_1 = 1 + 2 L_k^{(i)}(\sigma).
   $$

---

## Theorem 2 (Exact Multi-Good Supply-Shock Welfare Band)

Fix $n, m \ge 2$, $\sigma \in (0, 1)^n$, a buyer $i \in [n]$, and a supply-multiplier vector $g = (g_1, \dots, g_m) \in \mathbb{R}_{++}^m$ with nondecreasing order statistics $g_{(1)} \le \dots \le g_{(m)}$.

1. **Uniform Scaling.** If $g_1 = \dots = g_m = g_0 > 0$, then for every strictly positive market $(B, s, a) \in \mathbb{R}_{++}^n \times \mathbb{R}_{++}^m \times \mathbb{R}_{++}^{n \times m}$,
   $$
   \frac{V_i(g \odot s)}{V_i(s)} = g_0 = \prod_{t=1}^m g_{(t)}^{w_t^{*(i)}} = \prod_{t=1}^m g_{(m + 1 - t)}^{w_t^{*(i)}}.
   $$

2. **Strict Two-Sided Band and Exact Sharpness for Non-Uniform Shocks.** If $g$ is non-uniform ($g_{(1)} < g_{(m)}$), then for every strictly positive market $(B, s, a) \in \mathbb{R}_{++}^n \times \mathbb{R}_{++}^m \times \mathbb{R}_{++}^{n \times m}$,
   $$
   \prod_{t=1}^m g_{(t)}^{w_t^{*(i)}} < \frac{V_i(g \odot s)}{V_i(s)} < \prod_{t=1}^m g_{(m + 1 - t)}^{w_t^{*(i)}},
   $$
   and both endpoints are the exact infimum and supremum of $V_i(g \odot s) / V_i(s)$ over $(B, s, a) \in \mathbb{R}_{++}^n \times \mathbb{R}_{++}^m \times \mathbb{R}_{++}^{n \times m}$:
   $$
   \inf_{B, s, a} \frac{V_i(g \odot s)}{V_i(s)} = \prod_{t=1}^m g_{(t)}^{w_t^{*(i)}}, \qquad
   \sup_{B, s, a} \frac{V_i(g \odot s)}{V_i(s)} = \prod_{t=1}^m g_{(m + 1 - t)}^{w_t^{*(i)}}.
   $$

---

## Theorem 3 (Size-Uniformity Thresholds for Intervals and Sequences)

1. **Interval Thresholds.** Fix any $0 < \sigma_{\min} \le \sigma_{\max} < 1$.
   - *Fixed-cardinality $q$-good shocks:* Fix an integer $q \ge 1$ and scalar $g > 1$. There exist constants $0 < L \le U < \infty$ such that $L \le V_i(s^{(S, g)})/V_i(s) \le U$ for all integers $n, m \ge 2$ with $m \ge q + 1$, all elasticity profiles $\sigma \in [\sigma_{\min}, \sigma_{\max}]^n$, all strictly positive markets $(B, s, a)$, all buyers $i \in [n]$, and all subsets $S \subset [m]$ with $|S| = q$ **if and only if $\sigma_{\min} \ge \frac{1}{2}$**.
   - *Unconstrained subset shocks and bounded-dispersion shocks:* Fix $g > 1$ (respectively, fixed bounds $0 < g_{\min} < g_{\max}$). There exist constants $0 < L \le U < \infty$ such that $L \le V_i(s^{(S, g)})/V_i(s) \le U$ for all $n, m \ge 2$, all $\sigma \in [\sigma_{\min}, \sigma_{\max}]^n$, all $(B, s, a)$, all $i \in [n]$, and all nonempty proper subsets $S \subsetneq [m]$ (respectively, $L \le V_i(g \odot s)/V_i(s) \le U$ for all $g \in [g_{\min}, g_{\max}]^m$) **if and only if $\sigma_{\min} > \frac{1}{2}$**.

2. **Sequence Criteria.** Fix any infinite sequence of buyer elasticities $(\sigma_u)_{u \ge 1}$ in $(0, 1)$, and for each $n, m \ge 2$ consider markets with buyers $1, \dots, n$ (having elasticity profile $\sigma^{(n)} = (\sigma_1, \dots, \sigma_n)$) and $m$ goods.
   - *Fixed-cardinality $q$-good shocks:* For any fixed integer $q \ge 1$ and scalar $g > 1$, there exist constants $0 < L \le U < \infty$ such that $L \le V_i(s^{(S, g)})/V_i(s) \le U$ over all $n, m \ge 2$ with $m \ge q + 1$, all $(B, s, a)$, all $i \in [n]$, and all $|S| = q$ **if and only if**
     $$
     \sup_{n \ge 2,\; 1 \le t \le n - 1} \prod_{u=1}^t r_{(u)}^{(n)} < \infty
     \qquad \Longleftrightarrow \qquad
     \left(\sup_{u \ge 1} r_u < \infty \quad \text{and} \quad \prod_{u : \sigma_u < 1/2} r_u < \infty\right).
     $$
   - *Unconstrained subset shocks and bounded-dispersion shocks:* For any fixed $g > 1$ (respectively, fixed $0 < g_{\min} < g_{\max}$), there exist constants $0 < L \le U < \infty$ such that $L \le V_i(s^{(S, g)})/V_i(s) \le U$ over all $n, m \ge 2$, all $(B, s, a)$, all $i \in [n]$, and all nonempty proper $S \subsetneq [m]$ (respectively, $L \le V_i(g \odot s)/V_i(s) \le U$ over all $g \in [g_{\min}, g_{\max}]^m$) **if and only if**
     $$
     \sup_{n \ge 2} \sum_{t=1}^{n-1} \prod_{u=1}^t r_{(u)}^{(n)} < \infty.
     $$
     In particular, finitely many buyers with $\sigma_u \le \frac{1}{2}$ do not destroy size-uniform boundedness when $\limsup_{u \to \infty} r_u < 1$.
