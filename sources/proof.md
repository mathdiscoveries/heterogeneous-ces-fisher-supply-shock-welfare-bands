# Proof of Heterogeneous Majorization, Self-Elasticity Decoupling, and Multi-Good Supply-Shock Welfare Bands in CES Fisher Markets

All notation and definitions follow `target.md`. Throughout, $[N] := \{1, \dots, N\}$ and $\mathbf{1}_N := (1, \dots, 1)^T \in \mathbb{R}^N$. For any buyer elasticity $\sigma_u \in (0, 1)$, we have $\rho_u := 1 - 1/\sigma_u < 0$, $r_u := (1 - \sigma_u)/\sigma_u > 0$, $1 + r_u = 1/\sigma_u$, and $1/(\sigma_u \rho_u) = -1/(1 - \sigma_u)$.

---

## 1. Demand, Equilibrium Existence/Uniqueness, and Welfare-Elasticity Matrix

To treat strictly positive markets and boundary chain markets uniformly, define the effective-weight matrix $c = (c_{uj}) \in \mathbb{R}_{\ge 0}^{n \times m}$ by $c_{uj} := a_{uj}^{\sigma_u}$ (with $0^{\sigma_u} := 0$) and the admissible domain
$$
\mathcal{C}_{n, m} := \left\{ c \in \mathbb{R}_{\ge 0}^{n \times m} : \sum_{j=1}^m c_{uj} > 0 \text{ for all } u \in [n], \text{ and } \sum_{u=1}^n c_{uj} > 0 \text{ for all } j \in [m] \right\}.
$$
For $c \in \mathcal{C}_{n, m}$ and $S_u := \{j \in [m] : c_{uj} > 0\} \neq \emptyset$, buyer $u$'s utility on $x_u \in \mathbb{R}_{\ge 0}^m$ is $u_u(x_u) := \bigl(\sum_{j \in S_u} c_{uj}^{1/\sigma_u} x_{uj}^{\rho_u}\bigr)^{1/\rho_u}$ if $x_{uj} > 0$ for all $j \in S_u$, and $0$ otherwise (agreeing with `target.md` whenever $c \in \mathbb{R}_{++}^{n \times m}$).

### Lemma 1.1 (Demand, Indirect Utility, and Unique Equilibrium on $\mathcal{C}_{n, m}$)
Fix $n, m \ge 2$, $\sigma \in (0, 1)^n$, $B \in \mathbb{R}_{++}^n$, $s \in \mathbb{R}_{++}^m$, and $c \in \mathcal{C}_{n, m}$.
1. At any $p \in \mathbb{R}_{++}^m$, buyer $u$'s unique optimal bundle subject to $\sum_{j=1}^m p_j x_{uj} \le B_u$ is
   $$
   x_{uj}^*(p) = \frac{B_u W_{uj}(p)}{p_j}, \qquad
   W_{uj}(p) := \frac{c_{uj} p_j^{1 - \sigma_u}}{D_u(p)}, \qquad
   D_u(p) := \sum_{\ell=1}^m c_{u\ell} p_\ell^{1 - \sigma_u} > 0,
   $$
   giving indirect utility $V_u(p; c) := u_u(x_u^*(p)) = B_u D_u(p)^{-1/(1 - \sigma_u)} > 0$ and $\frac{\partial \ln V_u(p; c)}{\partial \ln p_j} = -W_{uj}(p)$.
2. There exists a unique market-clearing price vector $p^*(s; c) \in \mathbb{R}_{++}^m$ satisfying
   $$
   E_j(p; c) := \sum_{u=1}^n B_u W_{uj}(p) = p_j s_j \qquad \text{for every } j \in [m].
   $$

*Proof.* (1) Any feasible $x_u$ with $x_{uj} = 0$ for some $j \in S_u$ gives $u_u(x_u) = 0$. For any feasible $x_u$ with $x_{uj} > 0$ on $S_u$, applying Hölder's inequality with conjugate exponents $1/\sigma_u > 1$ and $1/(1 - \sigma_u) > 1$ (using $\rho_u \sigma_u + (1 - \sigma_u) = 0$) gives
$$
D_u(p) = \sum_{j \in S_u} c_{uj} p_j^{1 - \sigma_u}
= \sum_{j \in S_u} \bigl(c_{uj}^{1/\sigma_u} x_{uj}^{\rho_u}\bigr)^{\sigma_u} (p_j x_{uj})^{1 - \sigma_u}
\le \left(\sum_{j \in S_u} c_{uj}^{1/\sigma_u} x_{uj}^{\rho_u}\right)^{\sigma_u} B_u^{1 - \sigma_u}.
$$
Raising both sides to $1/(\sigma_u \rho_u) = -1/(1 - \sigma_u) < 0$ yields $u_u(x_u) \le B_u D_u(p)^{-1/(1 - \sigma_u)}$, with equality if and only if $p \cdot x_u = B_u$, $x_{uj} = 0$ for $j \notin S_u$, and $c_{uj}^{1/\sigma_u} x_{uj}^{\rho_u} = \lambda_u p_j x_{uj}$ on $S_u$, which solves uniquely to $x_u = x_u^*(p)$. Differentiating $\ln V_u(p; c) = \ln B_u - \frac{1}{1 - \sigma_u} \ln D_u(p)$ gives $\frac{\partial \ln V_u}{\partial \ln p_j} = -W_{uj}(p)$.

(2) Define the dual potential on $\mathbb{R}_{++}^m$ by
$$
\Psi(p; s, c) := \sum_{j=1}^m s_j p_j - \sum_{u=1}^n \frac{B_u}{1 - \sigma_u} \ln D_u(p).
$$
Differentiating gives $\frac{\partial \Psi}{\partial p_j}(p) = s_j - E_j(p; c)/p_j$, so $\nabla_p \Psi(p) = 0$ is equivalent to market clearing, and
$$
\frac{\partial^2 \Psi}{\partial p_j \partial p_\ell}(p) = \frac{1}{p_j p_\ell} \sum_{u=1}^n B_u \bigl(\sigma_u \delta_{j\ell} W_{uj}(p) + (1 - \sigma_u) W_{uj}(p) W_{u\ell}(p)\bigr).
$$
For any $z \in \mathbb{R}^m \setminus \{0\}$, setting $y_j := z_j / p_j$,
$$
z^T \nabla_p^2 \Psi(p) z = \sum_{u=1}^n B_u \left[\sigma_u \sum_{j=1}^m W_{uj} y_j^2 + (1 - \sigma_u)\left(\sum_{j=1}^m W_{uj} y_j\right)^2\right] \ge \left(\min_{u \in [n]} \sigma_u\right) \sum_{j=1}^m E_j(p; c) y_j^2 > 0,
$$
since every column of $c \in \mathcal{C}_{n, m}$ has a positive entry so $E_j(p; c) > 0$. Thus $\nabla_p^2 \Psi(p) \succ 0$ on $\mathbb{R}_{++}^m$, proving uniqueness.

For existence, extend $\Psi$ continuously to $\mathbb{R}_{\ge 0}^m \to (-\infty, +\infty]$ via $-\ln 0 := +\infty$. Set $s_{\min} := \min_j s_j > 0$, $B_{\mathrm{tot}} := \sum_{u=1}^n B_u > 0$, and $C_{\max} := \max_u \sum_{j=1}^m c_{uj} > 0$. Whenever $p \in \mathbb{R}_{\ge 0}^m$ has $R := \|p\|_\infty > 0$, $D_u(p) \le C_{\max} R^{1 - \sigma_u}$ gives
$$
\Psi(p) \ge s_{\min} R - B_{\mathrm{tot}} \ln R - \left(\sum_{u=1}^n \frac{B_u}{1 - \sigma_u}\right) \ln C_{\max} \longrightarrow +\infty \qquad \text{as } R \to \infty.
$$
Pick $R_0 > 1$ such that $\Psi(p) > \Psi(\mathbf{1}_m)$ whenever $\|p\|_\infty > R_0$. By continuity on $[0, R_0]^m$, $\Psi$ attains a minimum at some $p^* \in [0, R_0]^m$ with $\Psi(p^*) \le \Psi(\mathbf{1}_m) < +\infty$, so $D_u(p^*) > 0$ for all $u \in [n]$. If $p_q^* = 0$ for some $q \in [m]$, pick $u_0 \in [n]$ with $c_{u_0, q} > 0$; for small $t > 0$,
$$
\Psi(p^* + t e_q) - \Psi(p^*) \le s_q t - \frac{B_{u_0}}{1 - \sigma_{u_0}} \ln\!\left(1 + \frac{c_{u_0, q} t^{1 - \sigma_{u_0}}}{D_{u_0}(p^*)}\right) < 0,
$$
since $0 < 1 - \sigma_{u_0} < 1$ implies $t^{1 - \sigma_{u_0}}/t \to +\infty$ as $t \to 0^+$, contradicting minimality of $p^*$. Hence $p^* \in \mathbb{R}_{++}^m$ and $\nabla_p \Psi(p^*) = 0$. $\square$

### Lemma 1.2 (Smoothness and Welfare-Elasticity Matrix)
Fix $n, m \ge 2$ and $\sigma \in (0, 1)^n$. On $\mathbb{R}_{++}^n \times \mathbb{R}_{++}^m \times \mathcal{C}_{n, m}$, the equilibrium map $(B, s, c) \mapsto p^*(B, s; c) \in \mathbb{R}_{++}^m$ is continuous, and for fixed $(B, c)$ it is $C^\infty$ in $s \in \mathbb{R}_{++}^m$. At $p = p^*(B, s; c)$, let $W = (W_{uj}(p)) \in \mathbb{R}_{\ge 0}^{n \times m}$ with rows $v_u^T := W_{u, \cdot}$ ($u \in [n]$), let $E_j := \sum_{u=1}^n B_u W_{uj} = p_j s_j > 0$, $D_E := \operatorname{diag}(E_1, \dots, E_m)$, $Q_{ju} := B_u W_{uj}/E_j$, $d_j := \sum_{u=1}^n Q_{ju} \sigma_u > 0$, $D_d := \operatorname{diag}(d_1, \dots, d_m)$, and $D_{1 - \sigma} := \operatorname{diag}(1 - \sigma_1, \dots, 1 - \sigma_n)$. Define
$$
H := \sum_{u=1}^n B_u \bigl(\sigma_u \operatorname{diag}(v_u) + (1 - \sigma_u) v_u v_u^T\bigr), \qquad
J := D_E^{-1} H = D_d + Q D_{1 - \sigma} W.
$$
Then $H \succ 0$, $H \mathbf{1}_m = E$, $J \mathbf{1}_m = \mathbf{1}_m$, and the welfare-elasticity matrix $M(s; c) = \bigl(\frac{\partial \ln V_i(s; c)}{\partial \ln s_j}\bigr)$ satisfies
$$
M(s; c) = W J^{-1} = W H^{-1} D_E, \qquad M(s; c) \mathbf{1}_m = \mathbf{1}_n.
$$

*Proof.* Set $y_j := \ln p_j$ and $F_j(y; B, s, c) := \ln E_j(e^y; B, c) - y_j - \ln s_j$ on the open domain where $D_u(e^y; c) > 0$ and $E_j(e^y; B, c) > 0$. Since $\frac{\partial W_{uj}}{\partial y_\ell} = (1 - \sigma_u) W_{uj}(\delta_{j\ell} - W_{u\ell})$,
$$
\frac{\partial F_j}{\partial y_\ell} = \sum_{u=1}^n Q_{ju}(1 - \sigma_u)(\delta_{j\ell} - W_{u\ell}) - \delta_{j\ell} = -d_j \delta_{j\ell} - \sum_{u=1}^n Q_{ju}(1 - \sigma_u) W_{u\ell} = -J_{j\ell}.
$$
Direct multiplication gives $(D_E J)_{j\ell} = \sum_{u=1}^n B_u (\sigma_u \delta_{j\ell} W_{uj} + (1 - \sigma_u) W_{uj} W_{u\ell}) = H_{j\ell}$, so $H = \operatorname{diag}(p) \nabla_p^2 \Psi(p) \operatorname{diag}(p) \succ 0$ by Lemma 1.1(2). Hence $J = D_E^{-1} H$ is invertible. Since $v_u^T \mathbf{1}_m = 1$, $H \mathbf{1}_m = \sum_{u=1}^n B_u (\sigma_u v_u + (1 - \sigma_u) v_u) = \sum_{u=1}^n B_u v_u = E$, so $J \mathbf{1}_m = \mathbf{1}_m$. By the Implicit Function Theorem and Lemma 1.1(2), $(B, s, c) \mapsto \ln p^*(B, s; c)$ is continuous on $\mathbb{R}_{++}^n \times \mathbb{R}_{++}^m \times \mathcal{C}_{n, m}$ and $C^\infty$ in $s$, with $\frac{\partial \ln p^*}{\partial \ln s} = -J^{-1}$. By Lemma 1.1(1) and the chain rule, $M = -W \frac{\partial \ln p^*}{\partial \ln s} = W J^{-1} = W H^{-1} D_E$, and $M \mathbf{1}_m = W J^{-1} \mathbf{1}_m = W \mathbf{1}_m = \mathbf{1}_n$. $\square$

---

## 2. Algebraic Structure and Exact Recursion of Heterogeneous Cascade Bounds

To unify all cases $n \ge m$ and $n < m$ (and also handle Cobb–Douglas buyers with $\sigma_u = 1$, $r_u = 0$), fix any integer $m \ge 1$ and any finite multiset $R = \{r_1, \dots, r_N\}$ of $N \ge 1$ nonnegative real numbers. Let $r_{(1)}(R) \ge r_{(2)}(R) \ge \dots \ge r_{(N)}(R) \ge 0$ be the nonincreasing rearrangement of $R$, and pad it with zeros by setting $r_{(t)}(R) := 0$ for all $t > N$. Define the $m$ **zero-padded cascade magnitudes**
$$
c_d(m, R) := \begin{cases}
\displaystyle\left(\prod_{t=1}^d r_{(t)}(R)\right)\bigl(1 + r_{(d+1)}(R)\bigr) & \text{if } 0 \le d \le m - 2, \\[10pt]
\displaystyle\prod_{t=1}^{m-1} r_{(t)}(R) & \text{if } d = m - 1,
\end{cases}
$$
with the empty product at $d = 0$ equal to $1$ (in particular, $c_0(1, R) = 1$ when $m = 1$, and $c_0(m, R) = 1 + r_{(1)}(R)$ when $m \ge 2$). For every integer $q \ge 0$, define:
- $G_m(q, R)$ as the sum of the $\min(q, \lceil m/2 \rceil)$ largest even-indexed values among $\{c_d(m, R) : 0 \le d \le m - 1,\; d \text{ even}\}$ (with $G_m(0, R) := 0$);
- $C_m(q, R)$ as the sum of the $\min(q, \lfloor m/2 \rfloor)$ largest odd-indexed values among $\{c_d(m, R) : 1 \le d \le m - 1,\; d \text{ odd}\}$ (with $C_m(0, R) := 0$, and $C_1(q, R) := 0$ for all $q \ge 0$).

### Lemma 2.1 (Equivalence with `target.md` and Partial-Sum Identities)
Fix integers $n, m \ge 2$, $\sigma \in (0, 1)^n$, and $i \in [n]$, with $k = \min(n, m)$ and $R^{(-i)} := \{r_u : u \in [n] \setminus \{i\}\}$ (so $N = n - 1 \ge 1$).
1. For $0 \le d \le k - 1$, $c_d(m, R^{(-i)}) = c_d^{(i)}(k, \sigma) > 0$, while for $k \le d \le m - 1$, $c_d(m, R^{(-i)}) = 0$. Consequently, the nonincreasing rearrangement of $\{(-1)^d c_d(m, R^{(-i)}) : 0 \le d \le m - 1\}$ coincides identically with $w^{(n, m; i)}(\sigma) = (w_1^{*(i)}, \dots, w_m^{*(i)})$.
2. $\sum_{d=0}^{k-1} (-1)^d c_d^{(i)}(k, \sigma) = \sum_{t=1}^m w_t^{*(i)} = 1$, $\sum_{d \text{ odd}} c_d^{(i)}(k, \sigma) = L_k^{(i)}(\sigma)$, and $\sum_{d \text{ even}} c_d^{(i)}(k, \sigma) = 1 + L_k^{(i)}(\sigma)$.
3. For every $q \in \{1, \dots, m - 1\}$,
   $$
   \sum_{t=1}^q w_t^{*(i)} = \min\Bigl(G_m\bigl(q, R^{(-i)}\bigr),\; 1 + C_m\bigl(m - q, R^{(-i)}\bigr)\Bigr),
   $$
   $$
   -\sum_{t=m - q + 1}^m w_t^{*(i)} = \min\Bigl(C_m\bigl(q, R^{(-i)}\bigr),\; G_m\bigl(m - q, R^{(-i)}\bigr) - 1\Bigr) > 0.
   $$

*Proof.* (1) Write $r_{(t)} := r_{(t)}(R^{(-i)})$, so $r_{(t)} = r_{(t)}^{(-i)} > 0$ for $1 \le t \le n - 1$ and $r_{(t)} = 0$ for $t \ge n$. If $n \ge m$, then $k = m$ and $d \le m - 1 \le n - 1$, so $c_d(m, R^{(-i)}) = c_d^{(i)}(k, \sigma)$ directly. If $n < m$, then $k = n$: for $0 \le d \le n - 2 = k - 2$, $r_{(d+1)} > 0$ gives $c_d(m, R^{(-i)}) = c_d^{(i)}(k, \sigma)$; at $d = n - 1 = k - 1 \le m - 2$, $r_{(n)} = 0$ gives $c_{n-1}(m, R^{(-i)}) = \bigl(\prod_{t=1}^{n-1} r_{(t)}\bigr)(1 + 0) = c_{k-1}^{(i)}(k, \sigma)$; and for $n \le d \le m - 1$, the product $\prod_{t=1}^d r_{(t)}$ contains $r_{(n)} = 0$, so $c_d(m, R^{(-i)}) = 0$. Thus the $m$-element multiset $\{(-1)^d c_d(m, R^{(-i)}) : 0 \le d \le m - 1\}$ is precisely $\{(-1)^d c_d^{(i)}(k, \sigma) : 0 \le d \le k - 1\}$ padded with $m - k$ zeros.

(2) Put $p_0 := 1$ and $p_t := \prod_{u=1}^t r_{(u)}^{(-i)}$ for $1 \le t \le k - 1$. Then $c_d^{(i)}(k, \sigma) = p_d + p_{d+1}$ for $0 \le d \le k - 2$ and $c_{k-1}^{(i)}(k, \sigma) = p_{k-1}$. Therefore
$$
\sum_{d=0}^{k-1} (-1)^d c_d^{(i)}(k, \sigma) = \sum_{d=0}^{k-2} (-1)^d (p_d + p_{d+1}) + (-1)^{k-1} p_{k-1} = p_0 = 1.
$$
Partitioning $\{1, \dots, k - 1\}$ into consecutive pairs $\{1, 2\}, \{3, 4\}, \dots$ (plus $\{k - 1\}$ if $k$ is even) gives $\sum_{1 \le d \le k-1,\, d \text{ odd}} c_d^{(i)}(k, \sigma) = \sum_{t=1}^{k-1} p_t = L_k^{(i)}(\sigma)$. Adding the alternating sum gives $\sum_{0 \le d \le k-1,\, d \text{ even}} c_d^{(i)}(k, \sigma) = 1 + L_k^{(i)}(\sigma)$.

(3) Write $G_k := G_m(\cdot, R^{(-i)})$ and $C_k := C_m(\cdot, R^{(-i)})$ (since the zero terms at $d \ge k$ never increase the sums of positive entries, $G_m(q, R^{(-i)})$ is the sum of the $\min(q, \lceil k/2 \rceil)$ largest even $c_d^{(i)}$'s, and $C_m(q, R^{(-i)})$ is the sum of the $\min(q, \lfloor k/2 \rfloor)$ largest odd $c_d^{(i)}$'s). The sorted vector $w^{*(i)}$ consists of the $\lceil k/2 \rceil$ strictly positive even values $c_d^{(i)}$ in nonincreasing order, followed by $m - k$ zeros, followed by the $\lfloor k/2 \rfloor$ strictly negative odd values $-c_d^{(i)}$ in nonincreasing order (largest magnitude last). For $q \in \{1, \dots, m - 1\}$:
- If $1 \le q \le \lceil k/2 \rceil$: $\sum_{t=1}^q w_t^{*(i)} = G_k(q)$, while $m - q \ge k - \lceil k/2 \rceil = \lfloor k/2 \rfloor$ gives $1 + C_k(m - q) = 1 + L_k^{(i)}(\sigma) \ge G_k(q)$.
- If $\lceil k/2 \rceil \le q \le m - \lfloor k/2 \rfloor$: $\sum_{t=1}^q w_t^{*(i)} = 1 + L_k^{(i)}(\sigma) = G_k(q) = 1 + C_k(m - q)$.
- If $m - \lfloor k/2 \rfloor < q \le m - 1$: $\sum_{t=1}^q w_t^{*(i)} = 1 - \sum_{t=q+1}^m w_t^{*(i)} = 1 + C_k(m - q) < 1 + L_k^{(i)}(\sigma) = G_k(q)$.

In all three regimes, $\sum_{t=1}^q w_t^{*(i)} = \min(G_k(q),\, 1 + C_k(m - q))$. Replacing $q$ by $m - q$ and using $\sum_{t=1}^m w_t^{*(i)} = 1$ gives $-\sum_{t=m-q+1}^m w_t^{*(i)} = \sum_{t=1}^{m-q} w_t^{*(i)} - 1 = \min(G_k(m - q) - 1,\, C_k(q))$, which is strictly positive because $G_k(m - q) \ge c_0^{(i)} = 1 + r_{(1)}^{(-i)} > 1$ and $C_k(q) \ge c_1^{(i)} \ge r_{(1)}^{(-i)} > 0$. $\square$

### Lemma 2.2 (Exact Cascade Recursion and Monotonicity)
Fix an integer $m \ge 2$ and a multiset $R = \{r_1, \dots, r_N\}$ of $N \ge 1$ nonnegative reals, with $r_{(1)} := r_{(1)}(R)$. For each $b \in [N]$, let $R_{-b} := R \setminus \{r_b\}$ (if $N = 1$, define $R_{-1} := \{0\}$), and let $R_{\max} := R \setminus \{r_{(1)}\}$ (deleting one copy of $r_{(1)}$, or $\{0\}$ if $N = 1$). Then:
1. *(Coordinate Monotonicity)* If $\widehat{R} = \{\hat{r}_1, \dots, \hat{r}_N\}$ satisfies $0 \le \hat{r}_u \le r_u$ for all $u \in [N]$, then $c_d(m, \widehat{R}) \le c_d(m, R)$ for all $0 \le d \le m - 1$, and hence $G_m(q, \widehat{R}) \le G_m(q, R)$ and $C_m(q, \widehat{R}) \le C_m(q, R)$ for all $q \ge 0$. Moreover, inserting or deleting zero entries in $R$ leaves $c_d(m, R)$, $G_m(q, R)$, and $C_m(q, R)$ unchanged.
2. *(Exact Recursion)* For every $q \ge 0$,
   $$
   C_m(q, R) = r_{(1)} \, G_{m-1}(q, R_{\max}),
   $$
   and for every $q \ge 1$,
   $$
   G_m(q, R) = \max\Bigl(\bigl(1 + r_{(1)}\bigr) + r_{(1)} \, C_{m-1}(q - 1, R_{\max}),\;\; r_{(1)} \, C_{m-1}(q, R_{\max})\Bigr).
   $$
3. *(Termwise Domination)* For every $b \in [N]$ and every $q \ge 0$,
   $$
   r_b \, G_{m-1}(q, R_{-b}) \le C_m(q, R), \qquad
   r_b \, C_{m-1}(q, R_{-b}) \le r_{(1)} \, C_{m-1}(q, R_{\max}) \le G_m(q, R).
   $$

*Proof.* (1) If $0 \le \hat{r}_u \le r_u$ for all $u$, then $r_{(t)}(\widehat{R}) \le r_{(t)}(R)$ for every $t \ge 1$, so every $c_d(m, \widehat{R}) \le c_d(m, R)$ and every top-$q$ sum is monotone. Inserting or deleting zeros does not change the padded sequence $(r_{(t)}(R))_{t \ge 1}$.

(2) Since $r_{(t)}(R_{\max}) = r_{(t+1)}(R)$ for every $t \ge 1$, direct substitution gives, for every $0 \le d' \le m - 2$,
$$
r_{(1)} \, c_{d'}(m - 1, R_{\max}) = c_{d' + 1}(m, R).
$$
As $d'$ ranges over the even indices in $\{0, \dots, m - 2\}$, $d = d' + 1$ ranges bijectively over the odd indices in $\{1, \dots, m - 1\}$, yielding $C_m(q, R) = r_{(1)} G_{m-1}(q, R_{\max})$. As $d'$ ranges over the odd indices in $\{1, \dots, m - 2\}$, $d = d' + 1$ ranges bijectively over the nonzero even indices $\{2, 4, \dots\} \cap \{0, \dots, m - 1\}$, while the remaining even index $d = 0$ has value $c_0(m, R) = 1 + r_{(1)}$. When choosing the $\min(q, \lceil m/2 \rceil)$ largest even values ($q \ge 1$), either $c_0(m, R)$ is included (together with the $\min(q - 1, \lfloor (m - 1)/2 \rfloor)$ largest values among $r_{(1)} c_{d'}(m - 1, R_{\max})$ for odd $d'$, giving $(1 + r_{(1)}) + r_{(1)} C_{m-1}(q - 1, R_{\max})$) or $c_0(m, R)$ is excluded (giving $r_{(1)} C_{m-1}(q, R_{\max})$). Since every choice of $q$ distinct even indices is at most $G_m(q, R)$ and one of these two choices achieves the top-$q$ sum, the maximum identity holds.

(3) Fix $b \in [N]$. For every integer $s \ge 1$, the product $r_b \prod_{t=1}^{s-1} r_{(t)}(R_{-b})$ is a product of $s$ entries from distinct indices of $R$ (or $0$ if $s > N$), hence is at most $\prod_{t=1}^s r_{(t)}(R) = r_{(1)} \prod_{t=1}^{s-1} r_{(t)}(R_{\max})$. Therefore, for every $0 \le d' \le m - 3$,
$$
r_b \, c_{d'}(m - 1, R_{-b}) = r_b \prod_{t=1}^{d'} r_{(t)}(R_{-b}) + r_b \prod_{t=1}^{d'+1} r_{(t)}(R_{-b}) \le \prod_{t=1}^{d'+1} r_{(t)}(R) + \prod_{t=1}^{d'+2} r_{(t)}(R) = c_{d'+1}(m, R) = r_{(1)} \, c_{d'}(m - 1, R_{\max}),
$$
and at $d' = m - 2$, $r_b \, c_{m-2}(m - 1, R_{-b}) = r_b \prod_{t=1}^{m-2} r_{(t)}(R_{-b}) \le \prod_{t=1}^{m-1} r_{(t)}(R) = c_{m-1}(m, R) = r_{(1)} \, c_{m-2}(m - 1, R_{\max})$. Taking the sum of the top $q$ even (resp. odd) indices and applying (2) yields both inequalities in (3). $\square$

---

## 3. Core Linear-Algebraic Lemmas

To carry out an induction on the number of goods $m$ while allowing Cobb–Douglas buyers ($\sigma_u = 1$, $r_u = 0$), we work with arbitrary **generalized elasticity profiles** $\sigma \in (0, 1]^n$, strictly positive budgets $B \in \mathbb{R}_{++}^n$, and strictly positive row-stochastic share matrices $W \in \mathbb{R}_{++}^{n \times m}$ ($W \mathbf{1}_m = \mathbf{1}_n$). Writing $v_u^T := W_{u, \cdot}$ ($u \in [n]$), we associate to $(B, W, \sigma)$ the symmetric positive definite matrix
$$
H := \sum_{u=1}^n B_u \bigl(\sigma_u \operatorname{diag}(v_u) + (1 - \sigma_u) v_u v_u^T\bigr) \succ 0, \qquad E := H \mathbf{1}_m = \sum_{u=1}^n B_u v_u \in \mathbb{R}_{++}^m,
$$
and the matrix $M := W H^{-1} D_E$ (so $M_{ij} = E_j (H^{-1} v_i)_j$ and $M \mathbf{1}_m = \mathbf{1}_n$). By Lemma 1.2, for any strictly positive market with $\sigma \in (0, 1)^n$, this $M$ is precisely the equilibrium welfare-elasticity matrix $M(s)$.

### Lemma 3.1 (Self-Elasticity Decoupling and $2 \times 2$ Compression Bound)
Fix $m \ge 2$, $n \ge 2$, $\sigma \in (0, 1]^n$, $B \in \mathbb{R}_{++}^n$, row-stochastic $W \in \mathbb{R}_{++}^{n \times m}$, and a buyer $i \in [n]$. Set $\widetilde{B}_i := B_i \sigma_i > 0$,
$$
K := \widetilde{B}_i \operatorname{diag}(v_i) + \sum_{u \neq i} B_u \bigl(\sigma_u \operatorname{diag}(v_u) + (1 - \sigma_u) v_u v_u^T\bigr) \succ 0, \qquad E' := K \mathbf{1}_m = \widetilde{B}_i v_i + \sum_{u \neq i} B_u v_u,
$$
and define the two vectors $p^{(0)}, p^{(\infty)} \in \mathbb{R}^m$ by
$$
p^{(0)}_j := E'_j (K^{-1} v_i)_j, \qquad
p^{(\infty)}_j := \frac{v_{ij} (K^{-1} v_i)_j}{v_i^T K^{-1} v_i} \qquad (j \in [m]).
$$
Then:
1. $p^{(0)}$ is buyer $i$'s row of the elasticity matrix for the modified market in which buyer $i$ has $(\sigma'_i, B'_i) := (1, \widetilde{B}_i)$ while all $u \neq i$ keep $(\sigma_u, B_u)$ and $W$ is unchanged; in particular $\sum_{j=1}^m p^{(0)}_j = 1$. Moreover, $\sum_{j=1}^m p^{(\infty)}_j = 1$, and
   $$
   M_{i, \cdot} = (1 - \lambda) p^{(0)} + \lambda p^{(\infty)}, \qquad
   \lambda := \frac{B_i(1 - \sigma_i) v_i^T K^{-1} v_i}{1 + B_i(1 - \sigma_i) v_i^T K^{-1} v_i} \in [0, 1).
   $$
2. For every nonempty proper subset $S \subsetneq [m]$ of size $q \in \{1, \dots, m - 1\}$,
   $$
   -C_m\bigl(q, R^{(-i)}\bigr) < \sum_{j \in S} p^{(\infty)}_j < G_m\bigl(q, R^{(-i)}\bigr).
   $$

*Proof.* (1) Observe that $H = K + B_i(1 - \sigma_i) v_i v_i^T$ and $E = E' + B_i(1 - \sigma_i) v_i$. Setting $\alpha := 1 + B_i(1 - \sigma_i) v_i^T K^{-1} v_i \ge 1$, direct multiplication gives $H(K^{-1} v_i) = v_i + B_i(1 - \sigma_i)(v_i^T K^{-1} v_i) v_i = \alpha v_i$, so $H^{-1} v_i = \alpha^{-1} K^{-1} v_i$. Hence, for every $j \in [m]$,
$$
M_{ij} = E_j (H^{-1} v_i)_j = \frac{E'_j (K^{-1} v_i)_j + B_i(1 - \sigma_i) v_{ij} (K^{-1} v_i)_j}{\alpha} = (1 - \lambda) p^{(0)}_j + \lambda p^{(\infty)}_j,
$$
where $1 - \lambda = 1/\alpha$ and $\lambda = (\alpha - 1)/\alpha \in [0, 1)$. Clearly $\sum_j p^{(\infty)}_j = 1$, and $\sum_j p^{(0)}_j = (K \mathbf{1}_m)^T K^{-1} v_i = \mathbf{1}_m^T v_i = 1$.

(2) Fix a nonempty proper subset $S \subsetneq [m]$ of size $q \in \{1, \dots, m - 1\}$. Set $s := \min_{u \neq i} \sigma_u = \frac{1}{1 + r_{(1)}(R^{(-i)})} \in (0, 1]$. If $s = 1$, then $\sigma_u = 1$ for all $u \neq i$, so $K = D_0 := \widetilde{B}_i \operatorname{diag}(v_i) + \sum_{u \neq i} B_u \operatorname{diag}(v_u)$ is diagonal, whence $p^{(\infty)}_j = \frac{v_{ij}^2 / (D_0)_{jj}}{\sum_\ell v_{i\ell}^2 / (D_0)_{\ell\ell}} > 0$ for every $j \in [m]$. Therefore $0 = -C_m(q, R^{(-i)}) < \sum_{j \in S} p^{(\infty)}_j < 1 = G_m(q, R^{(-i)})$.

Now assume $s \in (0, 1)$, so $\kappa := 1/s = 1 + r_{(1)}(R^{(-i)}) > 1$. For every $u \neq i$ and every $z \in \mathbb{R}^m$, Cauchy–Schwarz on $\sum_{j=1}^m v_{uj} = 1$ gives $0 \le (v_u^T z)^2 \le \sum_{j=1}^m v_{uj} z_j^2 = z^T \operatorname{diag}(v_u) z$, so
$$
s \operatorname{diag}(v_u) \preceq \sigma_u \operatorname{diag}(v_u) + (1 - \sigma_u) v_u v_u^T \preceq \operatorname{diag}(v_u).
$$
Since $s \widetilde{B}_i \operatorname{diag}(v_i) \preceq \widetilde{B}_i \operatorname{diag}(v_i)$, summing over $u$ yields the Loewner sandwich $s D_0 \preceq K \preceq D_0$, where $D_0 := \widetilde{B}_i \operatorname{diag}(v_i) + \sum_{u \neq i} B_u \operatorname{diag}(v_u)$ is diagonal positive definite. Inverting gives $D_0^{-1} \preceq K^{-1} \preceq \kappa D_0^{-1}$, so the symmetric matrix $A := D_0^{1/2} K^{-1} D_0^{1/2}$ satisfies $I_m \preceq A \preceq \kappa I_m$.

Decompose $v_i = a + b$ where $a_j := v_{ij} \mathbf{1}_{j \in S}$ and $b_j := v_{ij} \mathbf{1}_{j \notin S}$. Since $v_i \in \mathbb{R}_{++}^m$ and $\emptyset \neq S \subsetneq [m]$, the vectors $\hat{a} := D_0^{-1/2} a / \|D_0^{-1/2} a\|_2$ and $\hat{b} := D_0^{-1/2} b / \|D_0^{-1/2} b\|_2$ are orthonormal in $\mathbb{R}^m$. Hence the $2 \times 2$ compression
$$
B_2 := \begin{pmatrix} \hat{a}^T A \hat{a} & \hat{a}^T A \hat{b} \\ \hat{b}^T A \hat{a} & \hat{b}^T A \hat{b} \end{pmatrix} = \begin{pmatrix} \alpha_1 & \beta \\ \beta & \alpha_2 \end{pmatrix}
$$
has eigenvalues $\mu_1 \ge \mu_2$ satisfying $1 \le \mu_2 \le \mu_1 \le \kappa$. By AM–GM ($\alpha_1 \alpha_2 \le (\frac{\alpha_1 + \alpha_2}{2})^2 = (\frac{\mu_1 + \mu_2}{2})^2$) and $\det B_2 = \alpha_1 \alpha_2 - \beta^2 = \mu_1 \mu_2$,
$$
\frac{\beta^2}{\alpha_1 \alpha_2} = 1 - \frac{\mu_1 \mu_2}{\alpha_1 \alpha_2} \le 1 - \frac{4 \mu_1 \mu_2}{(\mu_1 + \mu_2)^2} = \left(\frac{\mu_1 - \mu_2}{\mu_1 + \mu_2}\right)^2 \le \left(\frac{\kappa - 1}{\kappa + 1}\right)^2 =: \rho^2,
$$
where the last step uses $\mu_1/\mu_2 \le \kappa$ and monotonicity of $t \mapsto (t - 1)/(t + 1)$ on $[1, \infty)$. Setting $x := K^{-1/2} a$ and $y := K^{-1/2} b$, this reads $|\langle x, y \rangle| \le \rho \|x\|_2 \|y\|_2$. Writing $u := \|x\|_2 > 0$ and $w := \|y\|_2 > 0$, AM–GM gives
$$
\|x + y\|_2^2 \ge u^2 + w^2 - 2 \rho u w = \frac{1 - \rho}{2}(u + w)^2 + \frac{1 + \rho}{2}(u - w)^2 \ge \sqrt{1 - \rho^2}\, |u^2 - w^2|.
$$
Since $\frac{1}{\sqrt{1 - \rho^2}} = \frac{\kappa + 1}{2\sqrt{\kappa}} = \frac{1 + s}{2\sqrt{s}}$, it follows that
$$
\sum_{j \in S} p^{(\infty)}_j = \frac{\|x\|_2^2 + \langle x, y \rangle}{\|x + y\|_2^2} = \frac{1}{2} + \frac{u^2 - w^2}{2\|x + y\|_2^2} \le \frac{1}{2}\left(1 + \frac{1 + s}{2\sqrt{s}}\right) = \frac{(1 + \sqrt{s})^2}{4\sqrt{s}}.
$$
Setting $\tau := \sqrt{s} \in (0, 1)$, we have $\tau(1 + \tau)^2 = \tau^3 + 2\tau^2 + \tau < 1 + 2 + 1 = 4$, so
$$
\sum_{j \in S} p^{(\infty)}_j \le \frac{(1 + \tau)^2}{4\tau} < \frac{1}{\tau^2} = \frac{1}{s} = 1 + r_{(1)}(R^{(-i)}) = c_0\bigl(m, R^{(-i)}\bigr) \le G_m\bigl(q, R^{(-i)}\bigr).
$$
Applying the same upper bound to $S^c := [m] \setminus S$ (also nonempty and proper) gives
$$
\sum_{j \in S} p^{(\infty)}_j = 1 - \sum_{j \in S^c} p^{(\infty)}_j > 1 - \frac{1}{s} = -r_{(1)}(R^{(-i)}) \ge -c_1\bigl(m, R^{(-i)}\bigr) \ge -C_m\bigl(q, R^{(-i)}\bigr),
$$
since $m \ge 2$ and $q \ge 1$ ensure $C_m(q, R^{(-i)}) \ge c_1(m, R^{(-i)}) \ge r_{(1)}(R^{(-i)})$ (equal to $r_{(1)}(R^{(-i)})$ if $m = 2$, and $r_{(1)}(R^{(-i)})(1 + r_{(2)}(R^{(-i)})) \ge r_{(1)}(R^{(-i)})$ if $m \ge 3$). $\square$

### Lemma 3.2 (SVD Spectral Bound for the Schur-Complement Residual)
Fix $m \ge 2$, $n \ge 2$, $\sigma \in (0, 1]^n$ with $\sigma_i = 1$ ($r_i = 0$) and $r_{(1)}(R^{(-i)}) > 0$, $B \in \mathbb{R}_{++}^n$, and row-stochastic $W \in \mathbb{R}_{++}^{n \times m}$. Set $\widetilde{B}_u := B_u \sigma_u > 0$ for $u \in [n]$, $\widetilde{E}_\ell := \sum_{u=1}^n \widetilde{B}_u W_{u\ell} > 0$ for $\ell \in [m]$, and $U_0 := [n] \setminus \{i\}$. Fix any good $j \in [m]$ and set $G' := [m] \setminus \{j\}$ (of size $m - 1 \ge 1$). Define $C_{G'} \in \mathbb{R}_{++}^{U_0 \times G'}$ by $(C_{G'})_{u, \ell} := \sqrt{\widetilde{B}_u / \widetilde{E}_\ell}\, W_{u\ell}$, $A_{G'} := D_{r_{U_0}}^{1/2} C_{G'}$, and $z_j \in \mathbb{R}_{\ge 0}^{U_0}$ by $(z_j)_u := \sqrt{\widetilde{B}_u r_u}\, W_{uj}$. Let $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_{m-1} \ge 0$ be the eigenvalues of $A_{G'}^T A_{G'}$ (putting $\lambda_2 := 0$ when $m = 2$). Then:
1. $\|C_{G'}\|_2 < 1$, $\lambda_1 < r_{(1)}(R^{(-i)})$, and $\lambda_2 \le r_{(2)}(R^{(-i)})$ (with $r_{(2)}(R^{(-i)}) = 0$ if $n = 2$).
2. $\gamma_j := z_j^T \bigl(I_{U_0} + A_{G'} A_{G'}^T\bigr)^{-1} z_j > 0$, and for every subset $S \subseteq G'$ (letting $I_S := \operatorname{diag}(\mathbf{1}_S)$ on $G'$),
   $$
   \Theta(S) := z_j^T A_{G'} \bigl(I_{G'} + A_{G'}^T A_{G'}\bigr)^{-1} I_S A_{G'}^T z_j
   $$
   satisfies
   $$
   -\frac{1}{4} \lambda_1 \lambda_2 \, \gamma_j \le \Theta(S) \le \lambda_1 \, \gamma_j.
   $$

*Proof.* (1) For any $x \in \mathbb{R}^{G'} \setminus \{0\}$, Cauchy–Schwarz, $\sum_{\ell \in G'} W_{u\ell} = 1 - W_{uj} < 1$, and $\sum_{u \in U_0} \widetilde{B}_u W_{u\ell} = \widetilde{E}_\ell - \widetilde{B}_i W_{i\ell} < \widetilde{E}_\ell$ give
$$
\|C_{G'} x\|_2^2 = \sum_{u \in U_0} \widetilde{B}_u \left(\sum_{\ell \in G'} W_{u\ell} \frac{x_\ell}{\sqrt{\widetilde{E}_\ell}}\right)^2
\le \sum_{u \in U_0} \widetilde{B}_u \left(\sum_{\ell \in G'} W_{u\ell}\right)\left(\sum_{\ell \in G'} W_{u\ell} \frac{x_\ell^2}{\widetilde{E}_\ell}\right)
< \sum_{\ell \in G'} \left(\frac{\sum_{u \in U_0} \widetilde{B}_u W_{u\ell}}{\widetilde{E}_\ell}\right) x_\ell^2 < \|x\|_2^2.
$$
Hence $\|C_{G'}\|_2 < 1$. Therefore, for every unit vector $x \in \mathbb{R}^{G'}$,
$$
x^T (A_{G'}^T A_{G'}) x = (C_{G'} x)^T D_{r_{U_0}} (C_{G'} x) \le r_{(1)}(R^{(-i)}) \|C_{G'} x\|_2^2 < r_{(1)}(R^{(-i)}),
$$
proving $\lambda_1 < r_{(1)}(R^{(-i)})$. If $m = 2$, $\lambda_2 = 0 \le r_{(2)}(R^{(-i)})$. If $n = 2$, $|U_0| = 1$ so $\operatorname{rank}(A_{G'}^T A_{G'}) \le 1$ and $\lambda_2 = 0 = r_{(2)}(R^{(-i)})$. If $m \ge 3$ and $n \ge 3$, let $u^* \in U_0$ attain $r_{u^*} = r_{(1)}(R^{(-i)})$ and consider the subspace $\mathcal{V} := \{x \in \mathbb{R}^{G'} : (C_{G'} x)_{u^*} = 0\}$, which has codimension at most $1$ in $\mathbb{R}^{G'}$. For every unit vector $x \in \mathcal{V}$, $x^T (A_{G'}^T A_{G'}) x = \sum_{u \in U_0 \setminus \{u^*\}} r_u (C_{G'} x)_u^2 \le r_{(2)}(R^{(-i)}) \|C_{G'} x\|_2^2 \le r_{(2)}(R^{(-i)})$, so $\lambda_2 \le r_{(2)}(R^{(-i)})$ by the Courant–Fischer min-max theorem.

(2) Since $r_{(1)}(R^{(-i)}) > 0$, $\widetilde{B}_u > 0$, and $W > 0$, both $z_j$ and $A_{G'}$ are nonzero; since $(I_{U_0} + A_{G'} A_{G'}^T)^{-1} \succ 0$, we have $\gamma_j > 0$. Let $A_{G'} = U \Sigma V^T$ be the compact singular value decomposition of $A_{G'}$, where $d_{\mathrm{rk}} := \operatorname{rank}(A_{G'}) \ge 1$, $U \in \mathbb{R}^{U_0 \times d_{\mathrm{rk}}}$ and $V \in \mathbb{R}^{G' \times d_{\mathrm{rk}}}$ have orthonormal columns, and $\Sigma = \operatorname{diag}(\sqrt{\lambda_1}, \dots, \sqrt{\lambda_{d_{\mathrm{rk}}}})$ with $\lambda_1 \ge \dots \ge \lambda_{d_{\mathrm{rk}}} > 0$. Write $z_j = U \xi + z_\perp$ with $\xi := U^T z_j \in \mathbb{R}^{d_{\mathrm{rk}}}$ and $U^T z_\perp = 0$, and set $\eta := (I_{d_{\mathrm{rk}}} + \Sigma^2)^{-1/2} \xi$. Then
$$
\gamma_j = \xi^T (I_{d_{\mathrm{rk}}} + \Sigma^2)^{-1} \xi + \|z_\perp\|_2^2 = \|\eta\|_2^2 + \|z_\perp\|_2^2 \ge \|\eta\|_2^2.
$$
Using $A_{G'}^T z_j = V \Sigma \xi$ and $z_j^T A_{G'} (I_{G'} + A_{G'}^T A_{G'})^{-1} = \xi^T \Sigma (I_{d_{\mathrm{rk}}} + \Sigma^2)^{-1} V^T$, we obtain
$$
\Theta(S) = \eta^T D_1 V^T I_S V D_2 \eta = \langle I_S V D_1 \eta,\; I_S V D_2 \eta \rangle,
$$
where $D_1 := \Sigma (I_{d_{\mathrm{rk}}} + \Sigma^2)^{-1/2} = \operatorname{diag}\!\bigl(\sqrt{\lambda_t / (1 + \lambda_t)}\bigr)_{t=1}^{d_{\mathrm{rk}}}$ and $D_2 := \Sigma (I_{d_{\mathrm{rk}}} + \Sigma^2)^{1/2} = \operatorname{diag}\!\bigl(\sqrt{\lambda_t (1 + \lambda_t)}\bigr)_{t=1}^{d_{\mathrm{rk}}}$.

Since $\|I_S V y\|_2 \le \|V y\|_2 = \|y\|_2$ for every $y \in \mathbb{R}^{d_{\mathrm{rk}}}$, and both $t \mapsto t/(1 + t)$ and $t \mapsto t(1 + t)$ are increasing on $[0, \infty)$, Cauchy–Schwarz yields
$$
\Theta(S) \le \|D_1 \eta\|_2 \|D_2 \eta\|_2 \le \sqrt{\frac{\lambda_1}{1 + \lambda_1} \cdot \lambda_1 (1 + \lambda_1)}\, \|\eta\|_2^2 = \lambda_1 \|\eta\|_2^2 \le \lambda_1 \gamma_j.
$$
For the lower bound, set $c := \sqrt{1 + \lambda_1} > 0$. By polarization and $\|I_S V y\|_2 \le \|y\|_2$,
$$
\Theta(S) = \frac{1}{4}\left\|I_S V\left(c D_1 + \frac{1}{c} D_2\right)\eta\right\|_2^2 - \frac{1}{4}\left\|I_S V\left(c D_1 - \frac{1}{c} D_2\right)\eta\right\|_2^2 \ge -\frac{1}{4}\left\|\left(c D_1 - \frac{1}{c} D_2\right)\eta\right\|_2^2.
$$
For each $t \in \{1, \dots, d_{\mathrm{rk}}\}$, the $t$-th diagonal entry of $c D_1 - \frac{1}{c} D_2$ is
$$
\sqrt{1 + \lambda_1}\sqrt{\frac{\lambda_t}{1 + \lambda_t}} - \frac{1}{\sqrt{1 + \lambda_1}}\sqrt{\lambda_t(1 + \lambda_t)} = \sqrt{\frac{\lambda_t}{(1 + \lambda_1)(1 + \lambda_t)}}\, (\lambda_1 - \lambda_t).
$$
At $t = 1$ this entry vanishes identically; in particular, if $d_{\mathrm{rk}} = 1$ then $\Theta(S) \ge 0 = -\frac{1}{4}\lambda_1 \lambda_2 \gamma_j$. If $d_{\mathrm{rk}} \ge 2$, then for every $2 \le t \le d_{\mathrm{rk}}$, $0 < \lambda_t \le \lambda_2 \le \lambda_1$ gives
$$
\frac{\lambda_t (\lambda_1 - \lambda_t)^2}{(1 + \lambda_1)(1 + \lambda_t)} \le \frac{\lambda_2 \lambda_1^2}{1 + \lambda_1} < \lambda_1 \lambda_2,
$$
whence $\bigl\|\bigl(c D_1 - \frac{1}{c} D_2\bigr)\eta\bigr\|_2^2 \le \lambda_1 \lambda_2 \|\eta\|_2^2 \le \lambda_1 \lambda_2 \gamma_j$, and therefore $\Theta(S) \ge -\frac{1}{4}\lambda_1 \lambda_2 \gamma_j$. $\square$

### Lemma 3.3 (Diagonal Entry Bound)
Under the hypotheses of Lemma 3.2 (with $\sigma_i = 1$ and $r_{(1)}(R^{(-i)}) > 0$), let $K := D_{\widetilde{E}} + \sum_{u \in U_0} \widetilde{B}_u r_u v_u v_u^T$, $E' := K \mathbf{1}_m$, and $J' := D_{E'}^{-1} K$. Then for every $j \in [m]$,
$$
0 < (J'^{-1})_{j, j} < 1 + r_{(1)}\bigl(R^{(-i)}\bigr).
$$

*Proof.* Set $C \in \mathbb{R}_{++}^{U_0 \times m}$ by $C_{u, \ell} := \sqrt{\widetilde{B}_u / \widetilde{E}_\ell}\, W_{u\ell}$ and $A := D_{r_{U_0}}^{1/2} C$, so $K = D_{\widetilde{E}}^{1/2}(I_m + A^T A) D_{\widetilde{E}}^{1/2}$. Putting $\widetilde{L} := I_m + A^T A \succeq I_m$, Cramer's rule gives
$$
(K^{-1})_{j, j} = \frac{1}{\widetilde{E}_j} (\widetilde{L}^{-1})_{j, j} = \frac{1}{\widetilde{E}_j} \frac{\det\bigl(\widetilde{L}_{[m] \setminus \{j\}}\bigr)}{\det \widetilde{L}}.
$$
Let $\mu_1 \ge \dots \ge \mu_m \ge 1$ be the eigenvalues of $\widetilde{L}$ and $\nu_1 \ge \dots \ge \nu_{m-1} \ge 1$ be the eigenvalues of $\widetilde{L}_{[m] \setminus \{j\}}$. By Cauchy's interlacing theorem, $\nu_t \le \mu_t$ for $1 \le t \le m - 1$, and $\mu_m \ge 1$, so $0 < \det(\widetilde{L}_{[m] \setminus \{j\}})/\det \widetilde{L} = \mu_m^{-1} \prod_{t=1}^{m-1} (\nu_t / \mu_t) \le 1$. Meanwhile, putting $\widetilde{Q}_{ju} := \widetilde{B}_u W_{uj} / \widetilde{E}_j$, we have $\sum_{u \in U_0} \widetilde{Q}_{ju} = 1 - \widetilde{B}_i W_{ij} / \widetilde{E}_j < 1$, and
$$
\frac{E'_j}{\widetilde{E}_j} = \frac{\widetilde{E}_j + \sum_{u \in U_0} \widetilde{B}_u r_u W_{uj}}{\widetilde{E}_j} = 1 + \sum_{u \in U_0} \widetilde{Q}_{ju} r_u \le 1 + \left(\sum_{u \in U_0} \widetilde{Q}_{ju}\right) r_{(1)}\bigl(R^{(-i)}\bigr) < 1 + r_{(1)}\bigl(R^{(-i)}\bigr).
$$
Multiplying yields $0 < (J'^{-1})_{j, j} = E'_j (K^{-1})_{j, j} = \frac{E'_j}{\widetilde{E}_j} \frac{\det(\widetilde{L}_{[m]\setminus\{j\}})}{\det \widetilde{L}} < 1 + r_{(1)}(R^{(-i)})$. $\square$

---

## 4. Proof of Theorem 1 (Part 1) via Unified Induction on $m$

We first establish the strict two-sided subset bounds for all generalized profiles $\sigma \in (0, 1]^n$ by a single unified induction on the number of goods $m \ge 1$.

### Proposition 4.1 (Unified Strict Subset Bounds for All $m, n$)
For every integer $m \ge 1$, every integer $n \ge 2$, every $\sigma \in (0, 1]^n$, every $B \in \mathbb{R}_{++}^n$, every row-stochastic $W \in \mathbb{R}_{++}^{n \times m}$, every buyer $i \in [n]$, and every subset $S \subseteq [m]$ of cardinality $q := |S|$,
$$
-C_m\bigl(q, R^{(-i)}\bigr) \le \sum_{j \in S} M_{ij} \le G_m\bigl(q, R^{(-i)}\bigr),
$$
with **strict** inequalities whenever $1 \le q \le m - 1$.

*Proof.* We proceed by induction on $m \ge 1$ (simultaneously for all $n \ge 2$).

**Base case $m = 1$.** Here $W_{u, 1} = 1$ for all $u \in [n]$, so $H = \sum_{u=1}^n B_u = E_1$ and $M_{i, 1} = 1$. If $S = \emptyset$ ($q = 0$), $\sum_{j \in S} M_{ij} = 0 = -C_1(0, R^{(-i)}) = G_1(0, R^{(-i)})$; if $S = \{1\}$ ($q = 1$), $\sum_{j \in S} M_{ij} = 1$, while $-C_1(1, R^{(-i)}) = 0 \le 1 \le 1 = G_1(1, R^{(-i)})$. There are no subsets with $1 \le q \le m - 1$.

**Inductive step ($m - 1 \to m$, with $m \ge 2$).** Assume the claim holds for $m - 1$ goods (for all $n \ge 2$, $\sigma \in (0, 1]^n$, $B \in \mathbb{R}_{++}^n$, row-stochastic $W \in \mathbb{R}_{++}^{n \times (m-1)}$). Fix $n \ge 2$, $\sigma \in (0, 1]^n$, $B \in \mathbb{R}_{++}^n$, row-stochastic $W \in \mathbb{R}_{++}^{n \times m}$, and $i \in [n]$. For $S = \emptyset$ ($q = 0$), $\sum_{j \in S} M_{ij} = 0 = -C_m(0, R^{(-i)}) = G_m(0, R^{(-i)})$; for $S = [m]$ ($q = m$), $\sum_{j \in [m]} M_{ij} = 1$, while $-C_m(m, R^{(-i)}) \le 0 < 1 \le 1 + r_{(1)}(R^{(-i)}) \le G_m(m, R^{(-i)})$.

Now fix any nonempty proper subset $S \subsetneq [m]$ with $q = |S| \in \{1, \dots, m - 1\}$.

**Step 1 (Reduction to $\sigma_i = 1$ and $r_{(1)}(R^{(-i)}) > 0$).** By Lemma 3.1, $M_{i, \cdot} = (1 - \lambda) p^{(0)} + \lambda p^{(\infty)}$ with $\lambda \in [0, 1)$, where $p^{(\infty)}$ already satisfies $-C_m(q, R^{(-i)}) < \sum_{j \in S} p^{(\infty)}_j < G_m(q, R^{(-i)})$ strictly, and $p^{(0)}$ is buyer $i$'s elasticity row when buyer $i$ has $\sigma'_i = 1$ ($r'_i = 0$) and budget $\widetilde{B}_i = B_i \sigma_i > 0$. Thus it suffices to prove $-C_m(q, R^{(-i)}) < \sum_{j \in S} p^{(0)}_j < G_m(q, R^{(-i)})$, i.e., we may assume without loss of generality that $\sigma_i = 1$ ($r_i = 0$). If $r_{(1)}(R^{(-i)}) = 0$, then every buyer has $\sigma_u = 1$, so $H = D_E$ is diagonal and $M_{ij} = W_{ij} > 0$, giving $0 = -C_m(q, R^{(-i)}) < \sum_{j \in S} M_{ij} < 1 = G_m(q, R^{(-i)})$. Henceforth assume $\sigma_i = 1$ and $r_{(1)} := r_{(1)}(R^{(-i)}) > 0$.

Write $U_0 := [n] \setminus \{i\}$, $\widetilde{B}_u := B_u \sigma_u > 0$, $\widetilde{E}_\ell := \sum_{u=1}^n \widetilde{B}_u W_{u\ell} > 0$, $\widetilde{Q}_{\ell u} := \widetilde{B}_u W_{u\ell} / \widetilde{E}_\ell$, $K := D_{\widetilde{E}} + \sum_{u \in U_0} \widetilde{B}_u r_u v_u v_u^T$, $E' := K \mathbf{1}_m$, and $J' := D_{E'}^{-1} K$. For any subset $T \subseteq [m]$, set $u^{(T)} := (J')^{-1} \mathbf{1}_T = K^{-1} D_{E'} \mathbf{1}_T \in \mathbb{R}^m$, so $\sum_{j \in T} M_{ij} = v_i^T u^{(T)} = \sum_{j=1}^m W_{ij} u^{(T)}_j$.

**Step 2 (Exact Schur-Complement Bound for Any Unshocked Good $j \notin T$).** Let $T \subsetneq [m]$ be any nonempty subset of size $q' := |T| \in \{1, \dots, m - 1\}$, and fix any good $j \notin T$. Put $G' := [m] \setminus \{j\}$ (of size $m - 1$, with $T \subseteq G'$). Writing $K u^{(T)} = D_{E'} \mathbf{1}_T$ in block form separating $\{j\}$ and $G'$ (and noting $(D_{E'} \mathbf{1}_T)_j = 0$ since $j \notin T$) yields
$$
K_{jj} u^{(T)}_j + K_{j, G'} u^{(T)}_{G'} = 0, \qquad K_{G', j} u^{(T)}_j + K_{G', G'} u^{(T)}_{G'} = D_{E'_{G'}} \mathbf{1}_T.
$$
Setting $\widehat{K} := K_{G', G'} \succ 0$ and solving the second equation for $u^{(T)}_{G'}$ gives
$$
\bigl(K_{jj} - K_{j, G'} \widehat{K}^{-1} K_{G', j}\bigr) u^{(T)}_j = -K_{j, G'} \widehat{K}^{-1} D_{E'_{G'}} \mathbf{1}_T.
$$
Define the **normalized $(m - 1)$-good market** on $G'$ with the same $n$ buyers by setting, for every $u \in [n]$:
$$
\alpha_u := 1 - W_{uj} = \sum_{\ell \in G'} W_{u\ell} \in (0, 1), \qquad
\widehat{W}_{u, \ell} := \frac{W_{u\ell}}{\alpha_u} \;\; (\ell \in G'), \qquad
\hat{r}_u := \alpha_u r_u \in [0, r_u],
$$
$$
\widehat{\sigma}_u := \frac{1}{1 + \hat{r}_u} \in (0, 1], \qquad
\widehat{B}_u := \widetilde{B}_u \alpha_u (1 + \hat{r}_u) > 0.
$$
Then $\widehat{W} \in \mathbb{R}_{++}^{n \times (m-1)}$ is row-stochastic, $\widehat{B}_u \widehat{\sigma}_u = \widetilde{B}_u \alpha_u$, $\widehat{B}_u (1 - \widehat{\sigma}_u) = \widetilde{B}_u \alpha_u \hat{r}_u = \widetilde{B}_u \alpha_u^2 r_u$, and $\hat{r}_i = 0$ ($\widehat{\sigma}_i = 1$). Writing $\hat{v}_u := \widehat{W}_{u, \cdot}^T = v_{u, G'}/\alpha_u$, the SPD matrix $\widehat{H}$ and expenditure vector $\widehat{E} = \widehat{H} \mathbf{1}_{G'}$ of this $(m - 1)$-good market satisfy
$$
\widehat{H} = \sum_{u=1}^n \Bigl(\widetilde{B}_u \alpha_u \operatorname{diag}(v_{u, G'}/\alpha_u) + \widetilde{B}_u \alpha_u^2 r_u \frac{v_{u, G'} v_{u, G'}^T}{\alpha_u^2}\Bigr) = \operatorname{diag}(\widetilde{E}_{G'}) + \sum_{u \in U_0} \widetilde{B}_u r_u v_{u, G'} v_{u, G'}^T = \widehat{K},
$$
and for every $\ell \in G'$,
$$
\widehat{E}_\ell = \sum_{u=1}^n \widetilde{B}_u (1 + \alpha_u r_u) W_{u\ell} = \widetilde{E}_\ell + \sum_{u \in U_0} \widetilde{B}_u r_u (1 - W_{uj}) W_{u\ell} = E'_\ell - K_{\ell, j}.
$$
Hence $D_{E'_{G'}} \mathbf{1}_T = D_{\widehat{E}} \mathbf{1}_T + I_T K_{G', j}$. Let $\widehat{M}_{u, \ell} := \widehat{E}_\ell (\widehat{K}^{-1} \hat{v}_u)_\ell$ be the elasticity matrix of this $(m - 1)$-good market, and $\widehat{\bar{u}}_u^{(T)} := \sum_{\ell \in T} \widehat{M}_{u, \ell} = \frac{1}{\alpha_u} v_{u, G'}^T \widehat{K}^{-1} D_{\widehat{E}} \mathbf{1}_T$. Since $K_{j, G'} = \sum_{u \in U_0} \widetilde{B}_u r_u W_{uj} v_{u, G'}^T$, we obtain the exact decomposition
$$
K_{j, G'} \widehat{K}^{-1} D_{E'_{G'}} \mathbf{1}_T
= \underbrace{\widetilde{E}_j \sum_{u \in U_0} \widetilde{Q}_{ju} \hat{r}_u \, \widehat{\bar{u}}_u^{(T)}}_{=: \, \mathrm{Term}_1(T)} + \underbrace{K_{j, G'} \widehat{K}^{-1} I_T K_{G', j}}_{=: \, \mathrm{Term}_2(T)}.
$$
For the denominator, using the notation of Lemma 3.2 ($K_{G', j} = D_{\widetilde{E}_{G'}}^{1/2} A_{G'}^T z_j$ and $\widehat{K} = D_{\widetilde{E}_{G'}}^{1/2}(I_{G'} + A_{G'}^T A_{G'}) D_{\widetilde{E}_{G'}}^{1/2}$), we have
$$
\mathrm{Term}_2(T) = z_j^T A_{G'} \bigl(I_{G'} + A_{G'}^T A_{G'}\bigr)^{-1} I_T A_{G'}^T z_j = \Theta(T),
$$
and
$$
K_{jj} - K_{j, G'} \widehat{K}^{-1} K_{G', j} = \widetilde{E}_j + z_j^T z_j - z_j^T A_{G'}(I_{G'} + A_{G'}^T A_{G'})^{-1} A_{G'}^T z_j = \widetilde{E}_j + z_j^T (I_{U_0} + A_{G'} A_{G'}^T)^{-1} z_j = \widetilde{E}_j + \gamma_j,
$$
where $\gamma_j > 0$ by Lemma 3.2(2). Thus
$$
-u^{(T)}_j = \frac{\mathrm{Term}_1(T) + \mathrm{Term}_2(T)}{\widetilde{E}_j + \gamma_j}.
$$

We now bound both terms. For each $u \in U_0$, the multiset $\widehat{R}^{(-u)} := \{\hat{r}_b : b \in [n] \setminus \{u\}\}$ contains $\hat{r}_i = 0$ and the entries $\{\hat{r}_b : b \in U_0 \setminus \{u\}\}$ satisfying $0 \le \hat{r}_b \le r_b$. By the induction hypothesis for $m - 1$ goods and Lemma 2.2(1) (deleting the zero $\hat{r}_i$ and using coordinate monotonicity),
$$
-C_{m-1}\bigl(q', R^{(-i)}_{-u}\bigr) \le -C_{m-1}\bigl(q', \widehat{R}^{(-u)}\bigr) \le \widehat{\bar{u}}_u^{(T)} \le G_{m-1}\bigl(q', \widehat{R}^{(-u)}\bigr) \le G_{m-1}\bigl(q', R^{(-i)}_{-u}\bigr).
$$
Since $\sum_{u \in U_0} \widetilde{Q}_{ju} = 1 - \widetilde{Q}_{ji} < 1$ and $0 \le \hat{r}_u \le r_u$, Lemma 2.2(3) gives:
- *Upper bound on $\mathrm{Term}_1(T) / \widetilde{E}_j$:*
  $$
  \frac{\mathrm{Term}_1(T)}{\widetilde{E}_j} \le \sum_{u \in U_0} \widetilde{Q}_{ju} r_u G_{m-1}\bigl(q', R^{(-i)}_{-u}\bigr) \le \left(\sum_{u \in U_0} \widetilde{Q}_{ju}\right) C_m\bigl(q', R^{(-i)}\bigr) < C_m\bigl(q', R^{(-i)}\bigr),
  $$
  strictly since $C_m(q', R^{(-i)}) \ge r_{(1)} > 0$.
- *Lower bound on $\mathrm{Term}_1(T) / \widetilde{E}_j$:*
  $$
  -\frac{\mathrm{Term}_1(T)}{\widetilde{E}_j} \le \sum_{u \in U_0} \widetilde{Q}_{ju} r_u C_{m-1}\bigl(q', R^{(-i)}_{-u}\bigr) \le \left(\sum_{u \in U_0} \widetilde{Q}_{ju}\right) r_{(1)} C_{m-1}\bigl(q', R^{(-i)}_{\max}\bigr) \le r_{(1)} C_{m-1}\bigl(q', R^{(-i)}_{\max}\bigr),
  $$
  with strict inequality whenever $r_{(1)} C_{m-1}(q', R^{(-i)}_{\max}) > 0$.

For $\mathrm{Term}_2(T) = \Theta(T)$, Lemma 3.2 gives:
- *Upper bound on $\mathrm{Term}_2(T) / \gamma_j$:*
  $$
  \frac{\mathrm{Term}_2(T)}{\gamma_j} \le \lambda_1 < r_{(1)} \le C_m\bigl(q', R^{(-i)}\bigr).
  $$
- *Lower bound on $\mathrm{Term}_2(T) / \gamma_j$:* We distinguish the boundary cases $m = 2$ or $n = 2$ from $m, n \ge 3$.
  - If $m = 2$ or $n = 2$, then $\lambda_2 = 0$ by Lemma 3.2(1), while $C_{m-1}(q', R^{(-i)}_{\max}) = 0$ (since $C_1 \equiv 0$ when $m = 2$ and $R^{(-i)}_{\max} = \{0\}$ when $n = 2$). Lemma 3.2(2) therefore gives directly
    $$
    -\frac{\mathrm{Term}_2(T)}{\gamma_j} \le \frac{1}{4} \lambda_1 \lambda_2 = 0 = r_{(1)} C_{m-1}\bigl(q', R^{(-i)}_{\max}\bigr).
    $$
  - If $m \ge 3$ and $n \ge 3$, then $m - 1 \ge 2$ and $q' \ge 1$ imply $C_{m-1}(q', R^{(-i)}_{\max}) \ge c_1(m - 1, R^{(-i)}_{\max}) \ge r_{(1)}(R^{(-i)}_{\max}) = r_{(2)}(R^{(-i)})$. Using Lemma 3.2(1)–(2),
    $$
    -\frac{\mathrm{Term}_2(T)}{\gamma_j} \le \frac{1}{4} \lambda_1 \lambda_2 \le \frac{1}{4} r_{(1)} r_{(2)}\bigl(R^{(-i)}\bigr) \le r_{(1)} C_{m-1}\bigl(q', R^{(-i)}_{\max}\bigr),
    $$
    with strict inequality whenever $r_{(1)} C_{m-1}(q', R^{(-i)}_{\max}) > 0$ (since then $r_{(2)}(R^{(-i)}) > 0$, so $\frac{1}{4} r_{(1)} r_{(2)}(R^{(-i)}) < r_{(1)} r_{(2)}(R^{(-i)})$).

Combining the bounds on $\mathrm{Term}_1(T)/\widetilde{E}_j$ and $\mathrm{Term}_2(T)/\gamma_j$ (a strictly positive convex combination with weights $\widetilde{E}_j / (\widetilde{E}_j + \gamma_j)$ and $\gamma_j / (\widetilde{E}_j + \gamma_j)$) yields, for every nonempty $T \subsetneq [m]$ of size $q' \in \{1, \dots, m - 1\}$ and every $j \notin T$:
$$
-C_m\bigl(q', R^{(-i)}\bigr) < u^{(T)}_j \le r_{(1)} C_{m-1}\bigl(q', R^{(-i)}_{\max}\bigr),
$$
and moreover $u^{(T)}_j < G_m(q', R^{(-i)})$ strictly! Indeed, by Lemma 2.2(2), $G_m(q', R^{(-i)}) \ge \max\bigl(1 + r_{(1)},\; r_{(1)} C_{m-1}(q', R^{(-i)}_{\max})\bigr)$: if $r_{(1)} C_{m-1}(q', R^{(-i)}_{\max}) = 0$, then $u^{(T)}_j \le 0 < 1 + r_{(1)} \le G_m(q', R^{(-i)})$; if $r_{(1)} C_{m-1}(q', R^{(-i)}_{\max}) > 0$, then both $-\mathrm{Term}_1(T)/\widetilde{E}_j$ and $-\mathrm{Term}_2(T)/\gamma_j$ are strictly less than $r_{(1)} C_{m-1}(q', R^{(-i)}_{\max}) \le G_m(q', R^{(-i)})$.

**Step 3 (Bounds on $u^{(S)}_j$ for Every $j \in [m]$ and Conclusion).** Return to our fixed subset $S \subsetneq [m]$ of size $q \in \{1, \dots, m - 1\}$.
- For every $j \notin S$: Step 2 (with $T = S$) directly gives $-C_m(q, R^{(-i)}) < u^{(S)}_j < G_m(q, R^{(-i)})$.
- For every $j \in S$: decompose $\mathbf{1}_S = e_j + \mathbf{1}_{S \setminus \{j\}}$, so $u^{(S)}_j = (J'^{-1})_{j, j} + u^{(S \setminus \{j\})}_j$. By Lemma 3.3, $0 < (J'^{-1})_{j, j} < 1 + r_{(1)}$.
  - If $q = 1$, then $S \setminus \{j\} = \emptyset$, so $u^{(S \setminus \{j\})}_j = 0$, giving $-C_m(1, R^{(-i)}) < 0 < u^{(S)}_j < 1 + r_{(1)} \le G_m(1, R^{(-i)})$.
  - If $q \ge 2$, then $S' := S \setminus \{j\}$ is nonempty of size $q - 1 \in \{1, \dots, m - 2\}$ with $j \notin S'$. Applying Step 2 to $T = S'$ gives
    $$
    -C_m\bigl(q - 1, R^{(-i)}\bigr) < u^{(S')}_j \le r_{(1)} C_{m-1}\bigl(q - 1, R^{(-i)}_{\max}\bigr).
    $$
    Adding $0 < (J'^{-1})_{j, j} < 1 + r_{(1)}$ yields
    $$
    u^{(S)}_j > -C_m\bigl(q - 1, R^{(-i)}\bigr) \ge -C_m\bigl(q, R^{(-i)}\bigr),
    $$
    and, by Lemma 2.2(2),
    $$
    u^{(S)}_j < \bigl(1 + r_{(1)}\bigr) + r_{(1)} C_{m-1}\bigl(q - 1, R^{(-i)}_{\max}\bigr) \le G_m\bigl(q, R^{(-i)}\bigr).
    $$

Thus $-C_m(q, R^{(-i)}) < u^{(S)}_j < G_m(q, R^{(-i)})$ holds for **every** $j \in [m]$. Averaging over $j \in [m]$ with the strictly positive weights $W_{ij}$ ($\sum_{j=1}^m W_{ij} = 1$) gives
$$
-C_m\bigl(q, R^{(-i)}\bigr) < \sum_{j \in S} M_{ij} = \sum_{j=1}^m W_{ij} u^{(S)}_j < G_m\bigl(q, R^{(-i)}\bigr),
$$
completing the induction on $m$. $\square$

### Proof of Theorem 1 (Part 1)
Fix $n, m \ge 2$, $\sigma \in (0, 1)^n$, a strictly positive market $(B, s, a)$, and a buyer $i \in [n]$. By Lemma 1.2 and Lemma 2.1(2), $\sum_{j=1}^m M_{ij}(s) = 1 = \sum_{t=1}^m w_t^{*(i)}$. Fix any $q \in \{1, \dots, m - 1\}$ and choose a subset $S \subset [m]$ of size $q$ attaining the $q$ largest entries of $M_{i, \cdot}(s)$, so $\sum_{t=1}^q M_{i, (t)}(s) = \sum_{j \in S} M_{ij}(s)$. Applying Proposition 4.1 to $S$ gives $\sum_{j \in S} M_{ij}(s) < G_m(q, R^{(-i)})$, and applying Proposition 4.1 to the complement $S^c := [m] \setminus S$ (of size $m - q \in \{1, \dots, m - 1\}$) gives $\sum_{j \in S^c} M_{ij}(s) > -C_m(m - q, R^{(-i)})$, hence $\sum_{j \in S} M_{ij}(s) = 1 - \sum_{j \in S^c} M_{ij}(s) < 1 + C_m(m - q, R^{(-i)})$. Taking the minimum and invoking Lemma 2.1(3) yields
$$
\sum_{t=1}^q M_{i, (t)}(s) < \min\Bigl(G_m\bigl(q, R^{(-i)}\bigr),\; 1 + C_m\bigl(m - q, R^{(-i)}\bigr)\Bigr) = \sum_{t=1}^q w_t^{*(i)}.
$$
By definition, $w^{(n, m; i)}(\sigma)$ depends only on $R^{(-i)} = \{r_u : u \neq i\}$ and is independent of $\sigma_i$.

For the $\ell_1$ bound, let $S_+ := \{j \in [m] : M_{ij}(s) > 0\}$. Since $\sum_{j=1}^m M_{ij}(s) = 1$, $S_+$ is nonempty. If $S_+ = [m]$, then $\sum_{j=1}^m \max(M_{ij}(s), 0) = 1 < 1 + L_k^{(i)}(\sigma)$ (as $L_k^{(i)}(\sigma) \ge r_{(1)}^{(-i)} > 0$). If $1 \le |S_+| = q \le m - 1$, then by strict majorization and Lemma 2.1(2),
$$
\sum_{j=1}^m \max\bigl(M_{ij}(s), 0\bigr) = \sum_{j \in S_+} M_{ij}(s) \le \sum_{t=1}^q M_{i, (t)}(s) < \sum_{t=1}^q w_t^{*(i)} \le \sum_{t=1}^{\lceil k/2 \rceil} w_t^{*(i)} = 1 + L_k^{(i)}(\sigma).
$$
Since $|x| = 2\max(x, 0) - x$ and $\sum_{j=1}^m M_{ij}(s) = 1$, it follows that $\|M_{i, \cdot}(s)\|_1 = 2\sum_{j=1}^m \max(M_{ij}(s), 0) - 1 < 1 + 2 L_k^{(i)}(\sigma)$. $\square$

---

## 5. Proof of Theorem 2 (Uniform Scaling and Strict Global Band)

Fix $n, m \ge 2$, $\sigma \in (0, 1)^n$, a buyer $i \in [n]$, and a supply-multiplier vector $g = (g_1, \dots, g_m) \in \mathbb{R}_{++}^m$. Set $\ell_j := \ln g_j$, and pick a permutation $\pi$ of $[m]$ such that $g_{\pi(1)} \le g_{\pi(2)} \le \dots \le g_{\pi(m)}$, i.e., $g_{\pi(r)} = g_{(r)}$ and $\ell_{\pi(r)} = \ell_{(r)} := \ln g_{(r)}$.

**Part 1 (Uniform scaling).** If $g_1 = \dots = g_m = g_0 > 0$, then at prices $\tilde{p} := g_0^{-1} p^*(s)$, every buyer $u \in [n]$ has $W_{uj}(\tilde{p}) = \frac{c_{uj} g_0^{-(1 - \sigma_u)} p_j^*(s)^{1 - \sigma_u}}{\sum_\ell c_{u\ell} g_0^{-(1 - \sigma_u)} p_\ell^*(s)^{1 - \sigma_u}} = W_{uj}(p^*(s))$, so $E_j(\tilde{p}) = E_j(p^*(s)) = p_j^*(s) s_j = \tilde{p}_j (g_0 s_j)$ for all $j \in [m]$. By uniqueness (Lemma 1.1(2)), $p^*(g_0 s) = g_0^{-1} p^*(s)$. Consequently $D_i(p^*(g_0 s)) = g_0^{-(1 - \sigma_i)} D_i(p^*(s))$, so $V_i(g_0 s) = B_i D_i(p^*(g_0 s))^{-1/(1 - \sigma_i)} = g_0 V_i(s)$. By Lemma 2.1(2), $\prod_{t=1}^m g_0^{w_t^{*(i)}} = g_0$.

**Part 2 (Strict global band for non-uniform shocks).** Assume $g_{(1)} < g_{(m)}$, so $\ell_{(1)} < \ell_{(m)}$. Fix any strictly positive market $(B, s, a)$, and define the smooth path $s(t)_j := s_j g_j^t$ for $t \in [0, 1]$, so $s(0) = s$, $s(1) = g \odot s$, and $\frac{d}{dt} \ln s_j(t) = \ell_j$. By Lemma 1.2, $f(t) := \ln V_i(s(t))$ is $C^\infty$ on $[0, 1]$ with derivative
$$
f'(t) = \sum_{j=1}^m M_{ij}\bigl(s(t)\bigr) \ell_j = \sum_{r=1}^m M_{i, \pi(r)}\bigl(s(t)\bigr) \ell_{(r)}.
$$
Summing by parts using $\sum_{r=1}^m M_{i, \pi(r)}(s(t)) = 1$ gives
$$
f'(t) = \ell_{(1)} + \sum_{u=1}^{m-1} \bigl(\ell_{(u+1)} - \ell_{(u)}\bigr) \sum_{r=u+1}^m M_{i, \pi(r)}\bigl(s(t)\bigr).
$$
For every $u \in \{1, \dots, m - 1\}$, the subset $S_u := \{\pi(u + 1), \dots, \pi(m)\}$ has size $m - u \in \{1, \dots, m - 1\}$, so Theorem 1 (Part 1) and Lemma 2.1(3) (applied to $S_u$ and $S_u^c$) yield
$$
\sum_{t=u+1}^m w_t^{*(i)} = -\min\Bigl(C_m\bigl(m - u, R^{(-i)}\bigr),\; G_m\bigl(u, R^{(-i)}\bigr) - 1\Bigr) < \sum_{r=u+1}^m M_{i, \pi(r)}\bigl(s(t)\bigr) < \sum_{t=1}^{m-u} w_t^{*(i)}.
$$
Since $\ell_{(u+1)} - \ell_{(u)} \ge 0$ for all $u \in \{1, \dots, m - 1\}$ and strictly positive for at least one $u$ (because $\ell_{(1)} < \ell_{(m)}$), substituting these strict inequalities yields
$$
\ell_{(1)} + \sum_{u=1}^{m-1} \bigl(\ell_{(u+1)} - \ell_{(u)}\bigr) \sum_{t=u+1}^m w_t^{*(i)} < f'(t) < \ell_{(1)} + \sum_{u=1}^{m-1} \bigl(\ell_{(u+1)} - \ell_{(u)}\bigr) \sum_{t=1}^{m-u} w_t^{*(i)}.
$$
Using $\sum_{t=1}^m w_t^{*(i)} = 1$, the left-hand side rearranges to $\sum_{t=1}^m w_t^{*(i)} \bigl[\ell_{(1)} + \sum_{u=1}^{t-1} (\ell_{(u+1)} - \ell_{(u)})\bigr] = \sum_{t=1}^m w_t^{*(i)} \ell_{(t)}$, and the right-hand side rearranges to $\sum_{t=1}^m w_t^{*(i)} \bigl[\ell_{(1)} + \sum_{u=1}^{m-t} (\ell_{(u+1)} - \ell_{(u)})\bigr] = \sum_{t=1}^m w_t^{*(i)} \ell_{(m + 1 - t)}$. Integrating $f'(t)$ over $t \in [0, 1]$ and exponentiating proves
$$
\prod_{t=1}^m g_{(t)}^{w_t^{*(i)}} < \frac{V_i(g \odot s)}{V_i(s)} < \prod_{t=1}^m g_{(m + 1 - t)}^{w_t^{*(i)}}. \qquad \square
$$

---

## 6. Simultaneous Attainment and Exact Sharpness (Theorem 1 Part 2 & Theorem 2 Part 2)

We establish simultaneous attainment of $w^{(n, m; i)}(\sigma)$ and exact sharpness of both endpoints in Theorem 2 by constructing a heterogeneous $k \times k$ directed-chain sequence and then padding extra heterogeneous buyers ($n > k$) or dummy goods ($m > k$).

### Proposition 6.1 ($k \times k$ Heterogeneous Directed-Chain Sharpness)
Fix $k \ge 2$, any elasticity profile $\tilde{\sigma} = (\tilde{\sigma}_1, \dots, \tilde{\sigma}_k) \in (0, 1)^k$ with $\tilde{r}_u := (1 - \tilde{\sigma}_u)/\tilde{\sigma}_u > 0$, and any multiplier vector $h = (h_1, \dots, h_k) \in \mathbb{R}_{++}^k$. Define the ordered cascade magnitudes along buyers $2, \dots, k$:
$$
\tilde{c}_d := \left(\prod_{t=1}^d \tilde{r}_{t+1}\right)\bigl(1 + \tilde{r}_{d+2}\bigr) \quad (0 \le d \le k - 2), \qquad
\tilde{c}_{k-1} := \prod_{t=1}^{k-1} \tilde{r}_{t+1}.
$$
Then there exists a sequence of strictly positive $k \times k$ markets $(B^{(\nu)}, s^{(\nu)}, c^{(\nu)}) \in \mathbb{R}_{++}^k \times \mathbb{R}_{++}^k \times \mathbb{R}_{++}^{k \times k}$ (with weights $a_{uv}^{(\nu)} = (c_{uv}^{(\nu)})^{1/\tilde{\sigma}_u}$) such that as $\nu \to \infty$,
$$
M_{1, d+1}\bigl(s^{(\nu)}; c^{(\nu)}\bigr) \longrightarrow (-1)^d \tilde{c}_d \quad \text{for every } d \in \{0, \dots, k - 1\},
$$
and simultaneously
$$
\frac{V_1\bigl(h \odot s^{(\nu)}; c^{(\nu)}\bigr)}{V_1\bigl(s^{(\nu)}; c^{(\nu)}\bigr)} \longrightarrow \prod_{d=0}^{k-1} h_{d+1}^{(-1)^d \tilde{c}_d}.
$$

*Proof.* We construct a three-parameter family indexed by $\varepsilon \in (0, \frac{1}{2})$, $\beta \in (0, 1)$, and $\delta > 0$, taking limits in the order $\delta \downarrow 0$, then $\beta \downarrow 0$, then $\varepsilon \downarrow 0$.

**Step 1 (Boundary chain).** For $\varepsilon \in (0, \frac{1}{2})$ and $\beta \in (0, 1)$, define:
- budgets $B_u(\beta) := \beta^{k - u} > 0$ for $u \in [k]$ (so $B_k = 1$, and $B_u = \beta B_{u+1}$ for $1 \le u \le k - 1$);
- effective weights $c^{(0)}(\varepsilon) \in \mathcal{C}_{k, k}$ with $c^{(0)}_{1, 1} = 1$, $c^{(0)}_{1, v} = 0$ ($v \ge 2$), and for $u \in \{2, \dots, k\}$, $c^{(0)}_{u, u-1} = \varepsilon$, $c^{(0)}_{u, u} = 1 - \varepsilon$, and $c^{(0)}_{u, v} = 0$ otherwise;
- pre-shock supplies $s(\varepsilon, \beta) \in \mathbb{R}_{++}^k$ given by $s_1 := B_1 + \varepsilon B_2$, $s_v := (1 - \varepsilon) B_v + \varepsilon B_{v+1}$ ($2 \le v \le k - 1$), and $s_k := (1 - \varepsilon) B_k$.

At $p = \mathbf{1}_k$, $W_{1, 1}(\mathbf{1}_k) = 1$, $W_{u, u-1}(\mathbf{1}_k) = \varepsilon$, and $W_{u, u}(\mathbf{1}_k) = 1 - \varepsilon$ ($u \ge 2$), so $E_v(\mathbf{1}_k) = s_v$ for all $v \in [k]$. By Lemma 1.1(2), $p^*(s; c^{(0)}) = \mathbf{1}_k$, and $V_1(p; c^{(0)}) = B_1 / p_1$ for all $p \in \mathbb{R}_{++}^k$.

**Step 2 (Pre-shock elasticity row limit).** At $p = \mathbf{1}_k$, $Q_{1, 2}(\varepsilon, \beta) = \frac{\varepsilon}{\beta + \varepsilon}$, $Q_{v, v+1}(\varepsilon, \beta) = \frac{\varepsilon}{\beta(1 - \varepsilon) + \varepsilon}$ ($2 \le v \le k - 1$), and $Q_{k, k}(\varepsilon, \beta) = 1$. As $\beta \downarrow 0$ (fixed $\varepsilon$), $Q(\varepsilon, \beta) \to Q^{(0)}$ with $Q^{(0)}_{v, v+1} = 1$ ($1 \le v \le k - 1$), $Q^{(0)}_{k, k} = 1$, and all other entries $0$. As $\varepsilon \downarrow 0$, $W(\mathbf{1}_k) \to W^{(0)}$ with $W^{(0)}_{u, u} = 1$ ($u \in [k]$) and off-diagonals $0$, so $J(\varepsilon, \beta) = D_d + Q D_{1 - \tilde{\sigma}} W \to J^{(0)}$, the upper bidiagonal matrix with diagonal $(\tilde{\sigma}_2, \tilde{\sigma}_3, \dots, \tilde{\sigma}_k, 1)$ and superdiagonal $(1 - \tilde{\sigma}_2, 1 - \tilde{\sigma}_3, \dots, 1 - \tilde{\sigma}_k)$. Clearly $\det J^{(0)} = \prod_{u=2}^k \tilde{\sigma}_u > 0$. Setting $z^T := \bigl((-1)^d \tilde{c}_d\bigr)_{d=0}^{k-1}$, direct multiplication verifies $z^T J^{(0)} = e_1^T$:
- column $1$: $\tilde{c}_0 \tilde{\sigma}_2 = (1 + \tilde{r}_2) \tilde{\sigma}_2 = 1$;
- column $d + 1$ ($1 \le d \le k - 2$): $(-1)^{d-1}\bigl(\prod_{t=1}^{d-1}\tilde{r}_{t+1}\bigr)\frac{1 - \tilde{\sigma}_{d+1}}{\tilde{\sigma}_{d+1}} + (-1)^d\bigl(\prod_{t=1}^d \tilde{r}_{t+1}\bigr)\frac{\tilde{\sigma}_{d+2}}{\tilde{\sigma}_{d+2}} = 0$;
- column $k$: $(-1)^{k-2}\bigl(\prod_{t=1}^{k-2}\tilde{r}_{t+1}\bigr)\frac{1 - \tilde{\sigma}_k}{\tilde{\sigma}_k} + (-1)^{k-1}\prod_{t=1}^{k-1}\tilde{r}_{t+1} = 0$.

By continuity of matrix inversion on $\mathrm{GL}_k(\mathbb{R})$,
$$
\lim_{\varepsilon \downarrow 0} \lim_{\beta \downarrow 0} M_{1, \cdot}\bigl(s(\varepsilon, \beta); c^{(0)}(\varepsilon)\bigr) = e_1^T (J^{(0)})^{-1} = \bigl((-1)^d \tilde{c}_d\bigr)_{d=0}^{k-1}.
$$

**Step 3 (Post-shock $\beta = 0$ system and $\varepsilon \downarrow 0$ limit).** Dividing the post-shock clearing equation $E_k(p) = p_k h_k s_k$ by $B_k = 1$ and $E_v(p) = p_v h_v s_v$ by $B_{v+1}$ ($1 \le v \le k - 1$) shows that for every $\beta > 0$, $p \in \mathbb{R}_{++}^k$ clears $h \odot s(\varepsilon, \beta)$ if and only if $G(p, \beta) = 0$, where $G : \mathbb{R}_{++}^k \times \mathbb{R} \to \mathbb{R}^k$ is the $C^\infty$ map
$$
\begin{aligned}
G_k(p, \beta) &:= W_{k, k}(p) - (1 - \varepsilon) h_k p_k, \\
G_v(p, \beta) &:= \beta W_{v, v}(p) + W_{v+1, v}(p) - p_v h_v\bigl(\beta(1 - \varepsilon) + \varepsilon\bigr) \qquad (2 \le v \le k - 1), \\
G_1(p, \beta) &:= \beta + W_{2, 1}(p) - p_1 h_1(\beta + \varepsilon),
\end{aligned}
$$
with $W_{u, u-1}(p) = \frac{\varepsilon p_{u-1}^{1 - \tilde{\sigma}_u}}{\varepsilon p_{u-1}^{1 - \tilde{\sigma}_u} + (1 - \varepsilon) p_u^{1 - \tilde{\sigma}_u}}$ and $W_{u, u}(p) = 1 - W_{u, u-1}(p)$ for $u \in \{2, \dots, k\}$.

Set $\beta = 0$. The top pair $G_k(p^0, 0) = 0$ and $G_{k-1}(p^0, 0) = 0$ gives $(p_k^0)^{\tilde{\sigma}_k} = (h_k D_k)^{-1}$ and $(p_{k-1}^0)^{\tilde{\sigma}_k} = (h_{k-1} D_k)^{-1}$ where $D_k := \varepsilon (p_{k-1}^0)^{1 - \tilde{\sigma}_k} + (1 - \varepsilon)(p_k^0)^{1 - \tilde{\sigma}_k}$. Raising to $\tilde{r}_k = (1 - \tilde{\sigma}_k)/\tilde{\sigma}_k$ and substituting into $D_k$ yields $D_k = (\varepsilon h_{k-1}^{-\tilde{r}_k} + (1 - \varepsilon) h_k^{-\tilde{r}_k})^{\tilde{\sigma}_k}$, giving the unique positive solution
$$
p_k^0(\varepsilon) = h_k^{-1/\tilde{\sigma}_k}\bigl(\varepsilon h_{k-1}^{-\tilde{r}_k} + (1 - \varepsilon) h_k^{-\tilde{r}_k}\bigr)^{-1}, \qquad
p_{k-1}^0(\varepsilon) = h_{k-1}^{-1/\tilde{\sigma}_k}\bigl(\varepsilon h_{k-1}^{-\tilde{r}_k} + (1 - \varepsilon) h_k^{-\tilde{r}_k}\bigr)^{-1}.
$$
As $\varepsilon \downarrow 0$, $p_{k-1}^0(\varepsilon) \to L_{k-1} := h_{k-1}^{-1/\tilde{\sigma}_k} h_k^{\tilde{r}_k}$.

Proceeding recursively downward for $v = k - 2, k - 3, \dots, 1$: given $p_{v+1}^0(\varepsilon) > 0$, $G_v(p^0, 0) = 0$ is equivalent to
$$
\phi_v(p_v) := \varepsilon h_v p_v + (1 - \varepsilon) h_v \bigl(p_{v+1}^0(\varepsilon)\bigr)^{1 - \tilde{\sigma}_{v+1}} p_v^{\tilde{\sigma}_{v+1}} = 1.
$$
Since $\phi_v$ is continuous and strictly increasing on $(0, \infty)$ with $\phi_v(0^+) = 0$ and $\phi_v(\infty) = \infty$, there is a unique root $p_v^0(\varepsilon) > 0$. Moreover, $(1 - \varepsilon) h_v (p_{v+1}^0)^{1 - \tilde{\sigma}_{v+1}} (p_v^0)^{\tilde{\sigma}_{v+1}} < 1$ keeps $p_v^0(\varepsilon)$ uniformly bounded above whenever $p_{v+1}^0(\varepsilon) \to L_{v+1} \in (0, \infty)$, so $\varepsilon h_v p_v^0(\varepsilon) \to 0$ and hence
$$
p_v^0(\varepsilon) \xrightarrow{\varepsilon \downarrow 0} L_v := h_v^{-1/\tilde{\sigma}_{v+1}} L_{v+1}^{-\tilde{r}_{v+1}}.
$$
By downward induction on $v = k - 1, \dots, 1$ (checking the base $v = k - 1$ directly and substituting $\ln L_{v+1}$ into $\ln L_v = -(1 + \tilde{r}_{v+1})\ln h_v - \tilde{r}_{v+1} \ln L_{v+1}$),
$$
\ln L_v = -\sum_{t=v}^{k-1} (-1)^{t - v}\left(\prod_{s=v}^{t-1} \tilde{r}_{s+1}\right)(1 + \tilde{r}_{t+1}) \ln h_t - (-1)^{k - v}\left(\prod_{s=v}^{k-1} \tilde{r}_{s+1}\right) \ln h_k.
$$
Setting $v = 1$ and $d = t - 1$ gives
$$
\lim_{\varepsilon \downarrow 0} \ln \frac{1}{p_1^0(\varepsilon)} = -\ln L_1 = \sum_{d=0}^{k-1} (-1)^d \tilde{c}_d \ln h_{d+1}.
$$

**Step 4 ($\beta \downarrow 0$ and $\delta \downarrow 0$ via the Implicit Function Theorem).** Fix $\varepsilon \in (0, \frac{1}{2})$ and let $p^0 := p^0(\varepsilon)$. At $\beta = 0$, $D_p G(p^0, 0)$ is block upper-triangular with scalar diagonal entries
$$
\frac{\partial G_v}{\partial p_v}(p^0, 0) = \varepsilon h_v \bigl[(1 - \tilde{\sigma}_{v+1})(1 - W_{v+1, v}(p^0)) - 1\bigr] < -\tilde{\sigma}_{v+1} \varepsilon h_v < 0 \qquad (1 \le v \le k - 2)
$$
and bottom-right $2 \times 2$ block $J_{\mathrm{top}}$ satisfying, with $w_1 := W_{k, k-1}(p^0) = \varepsilon h_{k-1} p_{k-1}^0 \in (0, 1)$ and $w_2 := W_{k, k}(p^0) = 1 - w_1 \in (0, 1)$,
$$
J_{\mathrm{top}} \operatorname{diag}(p_{k-1}^0, p_k^0) = \begin{pmatrix} (1 - \tilde{\sigma}_k) w_1 w_2 - w_1 & -(1 - \tilde{\sigma}_k) w_1 w_2 \\ -(1 - \tilde{\sigma}_k) w_1 w_2 & (1 - \tilde{\sigma}_k) w_1 w_2 - w_2 \end{pmatrix},
$$
whose determinant is $\tilde{\sigma}_k w_1 w_2 > 0$. Thus $\det D_p G(p^0, 0) \neq 0$. By the Implicit Function Theorem and uniqueness of equilibrium for $\beta > 0$ (Lemma 1.1(2)), $p^*(h \odot s(\varepsilon, \beta); c^{(0)}) \to p^0(\varepsilon)$ as $\beta \downarrow 0$, so
$$
\lim_{\beta \downarrow 0} \frac{V_1\bigl(h \odot s(\varepsilon, \beta); c^{(0)}(\varepsilon)\bigr)}{V_1\bigl(s(\varepsilon, \beta); c^{(0)}(\varepsilon)\bigr)} = \frac{1}{p_1^0(\varepsilon)}.
$$
Finally, setting $c^{(\delta)} := c^{(0)}(\varepsilon) + \delta \mathbf{1}_k \mathbf{1}_k^T \in \mathbb{R}_{++}^{k \times k}$ and letting $\delta \downarrow 0$, continuity of $(s, c) \mapsto p^*(s; c)$ on $\mathbb{R}_{++}^k \times \mathcal{C}_{k, k}$ (Lemma 1.2) yields convergence of both $M_{1, \cdot}(s; c^{(\delta)})$ and $V_1(h \odot s; c^{(\delta)})/V_1(s; c^{(\delta)})$ to their boundary values. Diagonal extraction over $\nu = 1, 2, \dots$ produces the required sequence of strictly positive $k \times k$ markets. $\square$

### Lemma 6.2 (Heterogeneous Dimension Padding)
Fix $n, m \ge 2$ with $k = \min(n, m)$, an elasticity profile $\tilde{\sigma} = (\tilde{\sigma}_1, \dots, \tilde{\sigma}_n) \in (0, 1)^n$, a strictly positive $k \times k$ market $(B^{(k)}, s^{(k)}, c^{(k)}) \in \mathbb{R}_{++}^k \times \mathbb{R}_{++}^k \times \mathbb{R}_{++}^{k \times k}$ for buyers $1, \dots, k$ (with elasticities $\tilde{\sigma}_1, \dots, \tilde{\sigma}_k$), and any multiplier vector $h = (h_1, \dots, h_m) \in \mathbb{R}_{++}^m$ with $h_{\mathrm{act}} := (h_1, \dots, h_k)$. Then there exists a sequence of strictly positive $n \times m$ markets $(B^{(\nu)}, s^{(\nu)}, c^{(\nu)}) \in \mathbb{R}_{++}^n \times \mathbb{R}_{++}^m \times \mathbb{R}_{++}^{n \times m}$ (with elasticities $\tilde{\sigma}_1, \dots, \tilde{\sigma}_n$) such that as $\nu \to \infty$,
$$
M_{1, \cdot}\bigl(s^{(\nu)}; c^{(\nu)}\bigr) \longrightarrow \bigl(M_{1, \cdot}^{(k)}(s^{(k)}; c^{(k)}),\; \underbrace{0, \dots, 0}_{m - k}\bigr)
\qquad \text{and} \qquad
\frac{V_1\bigl(h \odot s^{(\nu)}; c^{(\nu)}\bigr)}{V_1\bigl(s^{(\nu)}; c^{(\nu)}\bigr)} \longrightarrow \frac{V_1^{(k)}\bigl(h_{\mathrm{act}} \odot s^{(k)}; c^{(k)}\bigr)}{V_1^{(k)}\bigl(s^{(k)}; c^{(k)}\bigr)}.
$$

*Proof.* If $n = m = k$, take the constant sequence.

**Case 1: $n > k = m$ (vanishing-budget extra heterogeneous buyers).** For $\eta > 0$, define the strictly positive $n \times k$ market $(B(\eta), s^{(k)}, c)$ by keeping $B_u(\eta) := B_u^{(k)}$ and $c_{u, \cdot} := c^{(k)}_{u, \cdot}$ for $u \in [k]$, and setting $B_u(\eta) := \eta$ and $c_{u, j} := 1$ for $u \in \{k + 1, \dots, n\}$ and $j \in [k]$. Since $c \in \mathbb{R}_{++}^{n \times k}$, each $E_j(e^y; B(\eta), c) = \sum_{u=1}^k B_u^{(k)} W_{uj}(e^y; c) + \eta \sum_{u=k+1}^n W_{uj}(e^y; c)$ is $C^\infty$ on $\mathbb{R}^k \times \mathbb{R}$ and strictly positive whenever $\eta \ge 0$; hence $\Omega := \{(y, \eta) \in \mathbb{R}^k \times \mathbb{R} : E_j(e^y; B(\eta), c) > 0 \text{ for all } j \in [k]\}$ is an open subset of $\mathbb{R}^k \times \mathbb{R}$ containing $\mathbb{R}^k \times [0, \infty)$. For any $\tilde{h} \in \{\mathbf{1}_k, h\}$, consider the $C^\infty$ map $F : \Omega \to \mathbb{R}^k$ given by $F_j(y, \eta) := \ln E_j(e^y; B(\eta), c) - y_j - \ln(\tilde{h}_j s_j^{(k)})$. At $\eta = 0$, $F(y, 0) = 0$ has the unique solution $y^0 := \ln p^*(\tilde{h} \odot s^{(k)}; c^{(k)})$ with $(y^0, 0) \in \Omega$ and Jacobian $D_y F(y^0, 0) = -J^{(k)}$, which is invertible (Lemma 1.2). By the Implicit Function Theorem on the open neighborhood $\Omega$ of $(y^0, 0)$ and uniqueness of equilibrium for $\eta > 0$ (Lemma 1.1(2)), $p^*(\tilde{h} \odot s^{(k)}; B(\eta)) \to p^*(\tilde{h} \odot s^{(k)}; c^{(k)})$ as $\eta \downarrow 0$. Hence $V_1(\tilde{h} \odot s^{(k)}; B(\eta)) \to V_1^{(k)}(\tilde{h} \odot s^{(k)}; c^{(k)})$ for both $\tilde{h} = \mathbf{1}_k$ and $\tilde{h} = h$. At $\tilde{h} = \mathbf{1}_k$, $H(\eta) \to H^{(k)}$, $E(\eta) \to E^{(k)}$, and $v_1(\eta) \to v_1^{(k)}$, so $M_{1, \cdot}(s^{(k)}; B(\eta)) \to M_{1, \cdot}^{(k)}(s^{(k)}; c^{(k)})$. Taking $\eta = 1/\nu$ proves Case 1.

**Case 2: $m > k = n$ (dummy-good padding).** For $\tau > 0$, define the strictly positive $k \times m$ market $(B^{(k)}, s(\tau), c(\tau))$ by
$$
c_{uj}(\tau) := \begin{cases} c_{uj}^{(k)} & \text{if } j \in [k], \\ \tau & \text{if } k + 1 \le j \le m, \end{cases}
\qquad
s_j(\tau) := \begin{cases} s_j^{(k)} & \text{if } j \in [k], \\ \tau & \text{if } k + 1 \le j \le m. \end{cases}
$$
Fix $\tilde{h} \in \{\mathbf{1}_m, h\}$, write $p = (p_{\mathrm{act}}, p_{\mathrm{dum}}) \in \mathbb{R}_{++}^k \times \mathbb{R}_{++}^{m-k}$, and set $D_u(p, \tau) := \sum_{j=1}^k c_{uj}^{(k)} p_j^{1 - \tilde{\sigma}_u} + \tau \sum_{\ell=k+1}^m p_\ell^{1 - \tilde{\sigma}_u}$, which is $C^\infty$ on $\mathbb{R}_{++}^m \times \mathbb{R}$ and strictly positive whenever $\tau \ge 0$. Thus $\mathcal{U} := \{(p, \tau) \in \mathbb{R}_{++}^m \times \mathbb{R} : D_u(p, \tau) > 0 \text{ for all } u \in [k]\}$ is an open subset of $\mathbb{R}_{++}^m \times \mathbb{R}$ containing $\mathbb{R}_{++}^m \times [0, \infty)$. Dividing the market-clearing equations for $\ell > k$ by $\tau > 0$ shows that for $\tau > 0$, $p \in \mathbb{R}_{++}^m$ clears $\tilde{h} \odot s(\tau)$ iff $\Phi(p, \tau) = 0$, where $\Phi : \mathcal{U} \to \mathbb{R}^m$ is the $C^\infty$ map
$$
\Phi_j(p, \tau) := \tilde{h}_j s_j^{(k)} - \sum_{u=1}^k B_u^{(k)} \frac{c_{uj}^{(k)} p_j^{-\tilde{\sigma}_u}}{D_u(p, \tau)} \;\; (j \in [k]), \qquad
\Phi_\ell(p, \tau) := \tilde{h}_\ell - \sum_{u=1}^k B_u^{(k)} \frac{p_\ell^{-\tilde{\sigma}_u}}{D_u(p, \tau)} \;\; (k + 1 \le \ell \le m).
$$
At $\tau = 0$, the first $k$ equations depend only on $p_{\mathrm{act}}$ and have the unique positive solution $p_{\mathrm{act}}^0 := p^*(\tilde{h}_{\mathrm{act}} \odot s^{(k)}; c^{(k)})$ (Lemma 1.1(2)). For each $\ell > k$, the function $\psi_\ell(p_\ell) := \sum_{u=1}^k \frac{B_u^{(k)}}{D_u(p_{\mathrm{act}}^0, 0)} p_\ell^{-\tilde{\sigma}_u}$ is continuous and strictly decreasing on $(0, \infty)$ with $\psi_\ell(0^+) = +\infty$ and $\psi_\ell(\infty) = 0$ (since every $\tilde{\sigma}_u \in (0, 1)$), so $\Phi_\ell(p^0, 0) = 0$ has a unique positive root $p_\ell^0 > 0$. At $p^0 := (p_{\mathrm{act}}^0, p_{\mathrm{dum}}^0)$, we have $(p^0, 0) \in \mathcal{U}$ and $D_p \Phi(p^0, 0)$ is block lower-triangular with invertible top-left block $\nabla_p^2 \Psi^{(k)}(p_{\mathrm{act}}^0) \succ 0$, zero top-right block, and diagonal bottom-right block having strictly positive entries $\frac{\partial \Phi_\ell}{\partial p_\ell}(p^0, 0) = \sum_{u=1}^k \frac{\tilde{\sigma}_u B_u^{(k)}}{D_u(p_{\mathrm{act}}^0, 0)} (p_\ell^0)^{-\tilde{\sigma}_u - 1} > 0$. By the Implicit Function Theorem on the open neighborhood $\mathcal{U}$ of $(p^0, 0)$ and uniqueness of equilibrium for $\tau > 0$ (Lemma 1.1(2)), $p^*(\tilde{h} \odot s(\tau); c(\tau)) \to p^0$ as $\tau \downarrow 0$, giving $V_1(\tilde{h} \odot s(\tau); c(\tau)) \to V_1^{(k)}(\tilde{h}_{\mathrm{act}} \odot s^{(k)}; c^{(k)})$ for both $\tilde{h} = \mathbf{1}_m$ and $\tilde{h} = h$.

At $\tilde{h} = \mathbf{1}_m$, as $\tau \downarrow 0$: for all $u \in [k]$, $W_{uj}(\tau) \to W_{uj}^{(k)}(p_{\mathrm{act}}^0)$ for $j \in [k]$ and $W_{u\ell}(\tau) = O(\tau) \to 0$ for $\ell > k$. In $J(\tau) = D_d(\tau) + Q(\tau) D_{1 - \tilde{\sigma}} W(\tau)$, the top-left $k \times k$ block converges to $J^{(k)}$, the top-right $k \times (m - k)$ block is $O(\tau) \to 0$, the off-diagonal entries in the bottom-right $(m - k) \times (m - k)$ block are $O(\tau) \to 0$, and for $\ell > k$, $d_\ell(\tau) = \sum_{u=1}^k Q_{\ell u}(\tau) \tilde{\sigma}_u \in [\min_u \tilde{\sigma}_u, \max_u \tilde{\sigma}_u] \subset (0, 1)$ while $Q_{\ell u}(\tau) \in [0, 1]$ is bounded. Passing to a subsequence $\tau_\nu \downarrow 0$ along which the bottom-right diagonal converges to $D_0 \succ 0$ and the bottom-left block converges to some $Z \in \mathbb{R}^{(m-k) \times k}$, we obtain
$$
J(\tau_\nu) \longrightarrow \begin{pmatrix} J^{(k)} & 0 \\ Z & D_0 \end{pmatrix}, \qquad
J(\tau_\nu)^{-1} \longrightarrow \begin{pmatrix} (J^{(k)})^{-1} & 0 \\ -D_0^{-1} Z (J^{(k)})^{-1} & D_0^{-1} \end{pmatrix}.
$$
Multiplying on the left by $v_1(\tau_\nu)^T \to \bigl((v_1^{(k)})^T, 0\bigr)$ gives $M_{1, \cdot}(s(\tau_\nu); c(\tau_\nu)) \to \bigl(M_{1, \cdot}^{(k)}(s^{(k)}; c^{(k)}), 0, \dots, 0\bigr)$. $\square$

### Proof of Theorem 1 (Part 2) and Theorem 2 (Part 2, Sharpness)
Fix $n, m \ge 2$, $\sigma \in (0, 1)^n$, a buyer $i \in [n]$, and any multiplier vector $g \in \mathbb{R}_{++}^m$. Choose a buyer permutation $\tau_B$ of $[n]$ such that $\tau_B(1) = i$ and the next $k - 1$ buyers $\tau_B(2), \dots, \tau_B(k) \in [n] \setminus \{i\}$ attain the $k - 1$ largest values of $\{r_u : u \neq i\}$ in nonincreasing order: $r_{\tau_B(t+1)} = r_{(t)}^{(-i)}$ for $1 \le t \le k - 1$. Setting $\tilde{\sigma}_u := \sigma_{\tau_B(u)}$, the cascade magnitudes $\tilde{c}_d$ of Proposition 6.1 equal $c_d^{(i)}(k, \sigma)$ for all $0 \le d \le k - 1$.

Define the padded chain-weight vector $\tilde{w} \in \mathbb{R}^m$ by $\tilde{w}_{d+1} := (-1)^d c_d^{(i)}(k, \sigma)$ ($0 \le d \le k - 1$) and $\tilde{w}_r := 0$ ($k + 1 \le r \le m$). Choose good permutations $\pi_w$ and $\pi_g$ of $[m]$ such that $\tilde{w}_{\pi_w(t)} = w_t^{*(i)}$ and $g_{\pi_g(t)} = g_{(t)}$ for all $t \in [m]$. Set $\pi_{\mathrm{lo}} := \pi_g \circ \pi_w^{-1}$ and $h^{\mathrm{lo}} := g \circ \pi_{\mathrm{lo}}$; then $h^{\mathrm{lo}}_{\pi_w(t)} = g_{(t)}$, so
$$
\prod_{d=0}^{k-1} (h^{\mathrm{lo}}_{d+1})^{(-1)^d c_d^{(i)}(k, \sigma)} = \prod_{r=1}^m (h^{\mathrm{lo}}_r)^{\tilde{w}_r} = \prod_{t=1}^m g_{(t)}^{w_t^{*(i)}}.
$$
Combining Proposition 6.1 (with $h^{\mathrm{lo}}_{\mathrm{act}}$) and Lemma 6.2 (with $h^{\mathrm{lo}}$), and then relabeling buyers by $\tau_B^{-1}$ and goods by $\pi_{\mathrm{lo}}^{-1}$, produces a sequence of strictly positive $n \times m$ markets $(B^{(\nu)}, s^{(\nu)}, a^{(\nu)})$ (with original elasticity profile $\sigma$) along which:
1. the sorted elasticity row $\bigl(M_{i, (1)}(s^{(\nu)}), \dots, M_{i, (m)}(s^{(\nu)})\bigr)$ converges to $w^{(n, m; i)}(\sigma)$, hence $\|M_{i, \cdot}(s^{(\nu)})\|_1 \to \sum_{t=1}^m |w_t^{*(i)}| = \sum_{d=0}^{k-1} c_d^{(i)}(k, \sigma) = 1 + 2 L_k^{(i)}(\sigma)$ (by Lemma 2.1(2)), proving Theorem 1 (Part 2);
2. $V_i(g \odot s^{(\nu)}) / V_i(s^{(\nu)}) \to \prod_{t=1}^m g_{(t)}^{w_t^{*(i)}}$.

Analogously, defining $\pi_{\mathrm{hi}}$ by $\pi_{\mathrm{hi}}(\pi_w(t)) := \pi_g(m + 1 - t)$ ($t \in [m]$) and $h^{\mathrm{hi}} := g \circ \pi_{\mathrm{hi}}$ yields $\prod_{d=0}^{k-1} (h^{\mathrm{hi}}_{d+1})^{(-1)^d c_d^{(i)}(k, \sigma)} = \prod_{t=1}^m g_{(m + 1 - t)}^{w_t^{*(i)}}$, producing a sequence along which $V_i(g \odot s^{(\nu)})/V_i(s^{(\nu)}) \to \prod_{t=1}^m g_{(m + 1 - t)}^{w_t^{*(i)}}$. Together with Section 5, this proves Theorem 2 in full. $\square$

---

## 7. Proof of Theorem 3 (Size-Uniformity Thresholds for Intervals and Sequences)

We first record the exact fixed-size subset-shock and dispersion-shock bands implied by Theorem 2.

### Corollary 7.1 (Exact Subset-Shock and Bounded-Dispersion Bands for Fixed $(n, m, \sigma, i)$)
Fix $n, m \ge 2$, $\sigma \in (0, 1)^n$, and $i \in [n]$, with $k = \min(n, m)$. For $q \in \{1, \dots, m - 1\}$, set
$$
G_{n, m}^{(i)}(q, \sigma) := \sum_{t=1}^q w_t^{*(i)} = \min\Bigl(G_m\bigl(q, R^{(-i)}\bigr),\; 1 + C_m\bigl(m - q, R^{(-i)}\bigr)\Bigr),
$$
$$
C_{n, m}^{(i)}(q, \sigma) := -\sum_{t=m - q + 1}^m w_t^{*(i)} = \min\Bigl(C_m\bigl(q, R^{(-i)}\bigr),\; G_m\bigl(m - q, R^{(-i)}\bigr) - 1\Bigr) > 0.
$$
1. For every $q \in \{1, \dots, m - 1\}$ and $g > 1$, over all $(B, s, a) \in \mathbb{R}_{++}^n \times \mathbb{R}_{++}^m \times \mathbb{R}_{++}^{n \times m}$ and all $|S| = q$,
   $$
   g^{-C_{n, m}^{(i)}(q, \sigma)} < \frac{V_i(s^{(S, g)})}{V_i(s)} < g^{G_{n, m}^{(i)}(q, \sigma)}, \qquad
   \inf \frac{V_i(s^{(S, g)})}{V_i(s)} = g^{-C_{n, m}^{(i)}(q, \sigma)}, \qquad
   \sup \frac{V_i(s^{(S, g)})}{V_i(s)} = g^{G_{n, m}^{(i)}(q, \sigma)}.
   $$
2. For every $g > 1$, over all $(B, s, a)$ and all nonempty proper $S \subsetneq [m]$,
   $$
   g^{-L_k^{(i)}(\sigma)} < \frac{V_i(s^{(S, g)})}{V_i(s)} < g^{1 + L_k^{(i)}(\sigma)}, \qquad
   \inf \frac{V_i(s^{(S, g)})}{V_i(s)} = g^{-L_k^{(i)}(\sigma)}, \qquad
   \sup \frac{V_i(s^{(S, g)})}{V_i(s)} = g^{1 + L_k^{(i)}(\sigma)}.
   $$
3. For any $0 < g_{\min} < g_{\max}$ with $\Delta := g_{\max}/g_{\min} > 1$, over all $(B, s, a)$ and all $g \in [g_{\min}, g_{\max}]^m$,
   $$
   g_{\min} \Delta^{-L_k^{(i)}(\sigma)} < \frac{V_i(g \odot s)}{V_i(s)} < g_{\max} \Delta^{L_k^{(i)}(\sigma)}, \qquad
   \inf \frac{V_i(g \odot s)}{V_i(s)} = g_{\min} \Delta^{-L_k^{(i)}(\sigma)}, \qquad
   \sup \frac{V_i(g \odot s)}{V_i(s)} = g_{\max} \Delta^{L_k^{(i)}(\sigma)}.
   $$

*Proof.* (1) For $g^{(S)}$ having $g$ on $S$ and $1$ on $S^c$, its nondecreasing order statistics are $m - q$ ones followed by $q$ copies of $g$, so $\prod_t (g^{(S)})_{(t)}^{w_t^{*(i)}} = g^{-C_{n, m}^{(i)}(q, \sigma)}$ and $\prod_t (g^{(S)})_{(m+1-t)}^{w_t^{*(i)}} = g^{G_{n, m}^{(i)}(q, \sigma)}$. Theorem 2 yields (1).

(2) For every $q \in \{1, \dots, m - 1\}$, $C_{n, m}^{(i)}(q, \sigma) \le C_m(q, R^{(-i)}) \le L_k^{(i)}(\sigma)$ and $G_{n, m}^{(i)}(q, \sigma) \le G_m(q, R^{(-i)}) \le 1 + L_k^{(i)}(\sigma)$. Equality holds in the first at $q = \lfloor k/2 \rfloor \in \{1, \dots, m - 1\}$ (since $m - \lfloor k/2 \rfloor \ge \lceil k/2 \rceil$ gives $G_m(m - q, R^{(-i)}) - 1 = L_k^{(i)}(\sigma) = C_m(q, R^{(-i)})$) and in the second at $q = \lceil k/2 \rceil \in \{1, \dots, m - 1\}$ (since $m - \lceil k/2 \rceil \ge \lfloor k/2 \rfloor$ gives $1 + C_m(m - q, R^{(-i)}) = 1 + L_k^{(i)}(\sigma) = G_m(q, R^{(-i)})$). Part (1) then gives (2).

(3) Write $g = g_{\min} \tilde{g}$ with $1 \le \tilde{g}_j \le \Delta$. Using Theorem 2 and $\sum_t w_t^{*(i)} = 1$: since $w_t^{*(i)} \ge 0$ for $t \le \lceil k/2 \rceil$ (where $\tilde{g}_{(t)} \ge 1$) and $w_t^{*(i)} \le 0$ for $t > m - \lfloor k/2 \rfloor$ (where $\tilde{g}_{(t)} \le \Delta$),
$$
\frac{V_i(g \odot s)}{V_i(s)} \ge g_{\min} \prod_{t=1}^m \tilde{g}_{(t)}^{w_t^{*(i)}} \ge g_{\min} \Delta^{\sum_{t > m - \lfloor k/2 \rfloor} w_t^{*(i)}} = g_{\min} \Delta^{-L_k^{(i)}(\sigma)},
$$
strictly (strict in the first inequality if $g_{(1)} < g_{(m)}$ by Theorem 2(2), and $g_0 \ge g_{\min} > g_{\min} \Delta^{-L_k^{(i)}(\sigma)}$ if $g_1 = \dots = g_m = g_0$). Symmetrically,
$$
\frac{V_i(g \odot s)}{V_i(s)} \le g_{\min} \prod_{t=1}^m \tilde{g}_{(m + 1 - t)}^{w_t^{*(i)}} \le g_{\min} \Delta^{\sum_{t=1}^{\lceil k/2 \rceil} w_t^{*(i)}} = g_{\min} \Delta^{1 + L_k^{(i)}(\sigma)} = g_{\max} \Delta^{L_k^{(i)}(\sigma)},
$$
strictly. Sharpness follows by taking $g = g_{\min} g^{(S, \Delta)} \in \{g_{\min}, g_{\max}\}^m$ with $|S| = \lfloor k/2 \rfloor$ (infimum) and $|S| = \lceil k/2 \rceil$ (supremum) and applying Theorem 2(1) and Part (2). $\square$

### Proof of Theorem 3 (Part 1: Interval Thresholds)
Fix $0 < \sigma_{\min} \le \sigma_{\max} < 1$, and set $r_{\max} := (1 - \sigma_{\min})/\sigma_{\min} > 0$. For every $n \ge 2$ and $\sigma \in [\sigma_{\min}, \sigma_{\max}]^n$, every buyer satisfies $r_u \le r_{\max}$.

- **Fixed-$q$ shocks ($q \ge 1$, $g > 1$, $m \ge q + 1$):**
  If $\sigma_{\min} \ge \frac{1}{2}$, then $r_{\max} \le 1$, so for every $(n, m, \sigma, i)$ and every $0 \le d \le k - 1$, $c_d^{(i)}(k, \sigma) \le r_{\max}^d (1 + r_{\max}) \le 2$. Hence $C_{n, m}^{(i)}(q, \sigma) \le 2q$ and $G_{n, m}^{(i)}(q, \sigma) \le 2q$, giving the size-uniform bounds $g^{-2q} < V_i(s^{(S, g)})/V_i(s) < g^{2q}$ by Corollary 7.1(1).
  Conversely, if $\sigma_{\min} < \frac{1}{2}$, then $r_{\max} > 1$. Taking the homogeneous profile $\sigma = (\sigma_{\min}, \dots, \sigma_{\min}) \in [\sigma_{\min}, \sigma_{\max}]^n$ with $n = m = k \ge q + 2$ gives $m - q \ge 2$ and (for $k \ge 2q + 2$) $C_{k, k}^{(i)}(q, \sigma) = C_k(q, R^{(-i)}) \ge r_{\max}^{k-3}(1 + r_{\max}) \to +\infty$ and $G_{k, k}^{(i)}(q, \sigma) = G_k(q, R^{(-i)}) \ge r_{\max}^{k-3}(1 + r_{\max}) \to +\infty$ as $k \to \infty$. By Corollary 7.1(1), the infimum over $(n, m, \sigma, B, s, a, i, S)$ is $0$ and the supremum is $+\infty$.

- **Unconstrained subset shocks ($g > 1$) and bounded-dispersion shocks ($0 < g_{\min} < g_{\max}$, $\Delta = g_{\max}/g_{\min} > 1$):**
  If $\sigma_{\min} > \frac{1}{2}$, then $r_{\max} < 1$, so for every $(n, m, \sigma, i)$, $L_k^{(i)}(\sigma) \le \sum_{t=1}^{k-1} r_{\max}^t < \frac{r_{\max}}{1 - r_{\max}} = \frac{1 - \sigma_{\min}}{2\sigma_{\min} - 1} < \infty$. Corollary 7.1(2)–(3) yields size-uniform positive lower and finite upper bounds.
  Conversely, if $\sigma_{\min} \le \frac{1}{2}$, then $r_{\max} \ge 1$. Taking $\sigma = (\sigma_{\min}, \dots, \sigma_{\min}) \in [\sigma_{\min}, \sigma_{\max}]^n$ and $n = m = k \to \infty$ gives $L_k^{(i)}(\sigma) = \sum_{t=1}^{k-1} r_{\max}^t \ge k - 1 \to +\infty$. By Corollary 7.1(2)–(3), both shock families have infimum $0$ and supremum $+\infty$.

### Proof of Theorem 3 (Part 2: Sequence Criteria)
Fix a sequence $(\sigma_u)_{u \ge 1}$ in $(0, 1)$, with $r_u = (1 - \sigma_u)/\sigma_u > 0$. For $n \ge 2$ and $1 \le t \le n$, put $P_t^{(n)} := \prod_{u=1}^t r_{(u)}^{(n)}$, and define
$$
P_{\sup} := \sup_{n \ge 2,\; 1 \le t \le n - 1} P_t^{(n)}, \qquad
S_n := \sum_{t=1}^{n-1} P_t^{(n)}, \qquad
S_{\sup} := \sup_{n \ge 2} S_n.
$$
Set $\Pi_{>1} := \prod_{u : \sigma_u < 1/2} r_u = \sup\bigl\{\prod_{u \in F} r_u : F \subseteq \{u \ge 1 : r_u > 1\} \text{ finite}\bigr\} \in [1, +\infty]$ (empty product $= 1$).

**Step 1 (Equivalence of the product conditions).**
We show $P_{\sup} < \infty \iff (\sup_{u \ge 1} r_u < \infty \text{ and } \Pi_{>1} < \infty)$.
- *($\Rightarrow$)* Suppose $P_{\sup} < \infty$. For any $u \ge 1$, taking $n := \max(u, 2) \ge 2$ and $t := 1 \le n - 1$ gives $r_u \le r_{(1)}^{(n)} = P_1^{(n)} \le P_{\sup}$, so $\sup_u r_u \le P_{\sup} < \infty$. For the empty subset $F = \emptyset$, the empty product equals $1$; for any nonempty finite $F \subseteq \{u \ge 1 : r_u > 1\}$ of size $t := |F| \ge 1$, setting $n := \max(F) + 1 \ge t + 1 \ge 2$ gives $1 \le t \le n - 1$ and $F \subseteq [n]$, so $\prod_{u \in F} r_u \le \prod_{u=1}^t r_{(u)}^{(n)} = P_t^{(n)} \le P_{\sup}$. Taking the supremum over all finite subsets $F \subseteq \{u \ge 1 : r_u > 1\}$ (empty and nonempty) yields $\Pi_{>1} \le \max(1, P_{\sup}) < \infty$.
- *($\Leftarrow$)* Suppose $\sup_u r_u < \infty$ and $\Pi_{>1} < \infty$. For any $n \ge 2$ and $1 \le t \le n - 1$, in $P_t^{(n)} = \prod_{u=1}^t r_{(u)}^{(n)}$ each factor with $r_{(u)}^{(n)} \le 1$ is at most $1$, and the product of all factors exceeding $1$ is at most $\Pi_{>1}$. Hence $P_t^{(n)} \le \Pi_{>1}$ for all $n, t$, so $P_{\sup} \le \Pi_{>1} < \infty$.

**Step 2 (Fixed-$q$ shocks along the sequence).** Fix $q \ge 1$ and $g > 1$.
- *($\Leftarrow$)* Suppose $P_{\sup} < \infty$, and put $R := \sup_u r_u \le P_{\sup} < \infty$. For every $n, m \ge 2$ ($m \ge q + 1$), $i \in [n]$, and $k = \min(n, m)$, we have $r_{(u)}^{(-i)} \le r_{(u)}^{(n)}$ for all $1 \le u \le n - 1$, so $\prod_{u=1}^d r_{(u)}^{(-i)} \le P_d^{(n)} \le P_{\sup}$ for every $1 \le d \le k - 1$. Thus $c_0^{(i)}(k, \sigma^{(n)}) \le 1 + R$, $c_d^{(i)}(k, \sigma^{(n)}) \le P_{\sup}(1 + R)$ for $1 \le d \le k - 2$, and $c_{k-1}^{(i)}(k, \sigma^{(n)}) \le P_{\sup}$. Letting $M := \max(1 + R,\; P_{\sup}(1 + R)) < \infty$, we get $C_{n, m}^{(i)}(q, \sigma^{(n)}) \le q M$ and $G_{n, m}^{(i)}(q, \sigma^{(n)}) \le q M$, so Corollary 7.1(1) gives $g^{-q M} < V_i(s^{(S, g)})/V_i(s) < g^{q M}$ uniformly over all $(n, m, B, s, a, i, S)$.
- *($\Rightarrow$)* Suppose $P_{\sup} = +\infty$. Choose a sequence $(n_\nu, t_\nu)$ with $n_\nu \ge 2$, $1 \le t_\nu \le n_\nu - 1$, and $P_{t_\nu}^{(n_\nu)} \to +\infty$. For each $\nu$, consider markets with $n'_\nu := n_\nu + 1 \ge 3$ buyers, $m_\nu := n'_\nu + q \ge q + 3$ goods, and target buyer $i_\nu := n_\nu + 1$. Then $k_\nu := \min(n'_\nu, m_\nu) = n_\nu + 1$, the remaining buyers are precisely $\{1, \dots, n_\nu\}$, so $r_{(u)}^{(-i_\nu)} = r_{(u)}^{(n_\nu)}$ for all $1 \le u \le n_\nu$, and $m_\nu - q = k_\nu \ge \max(\lceil k_\nu/2 \rceil, \lfloor k_\nu/2 \rfloor)$, so complement duality does not truncate:
  $$
  G_{n'_\nu, m_\nu}^{(i_\nu)}(q, \sigma^{(n'_\nu)}) = G_{m_\nu}\bigl(q, R^{(-i_\nu)}\bigr) \ge \max_{d \text{ even}} c_d^{(i_\nu)}(k_\nu, \sigma^{(n'_\nu)}),
  $$
  $$
  C_{n'_\nu, m_\nu}^{(i_\nu)}(q, \sigma^{(n'_\nu)}) = C_{m_\nu}\bigl(q, R^{(-i_\nu)}\bigr) \ge \max_{d \text{ odd}} c_d^{(i_\nu)}(k_\nu, \sigma^{(n'_\nu)}).
  $$
  Set $d := t_\nu \in \{1, \dots, k_\nu - 2\}$. Then $d - 1 \in \{0, \dots, k_\nu - 3\}$, and both consecutive cascade magnitudes satisfy
  $$
  c_{d-1}^{(i_\nu)}(k_\nu, \sigma^{(n'_\nu)}) = P_{d-1}^{(n_\nu)} + P_d^{(n_\nu)} > P_{t_\nu}^{(n_\nu)}, \qquad
  c_d^{(i_\nu)}(k_\nu, \sigma^{(n'_\nu)}) = P_d^{(n_\nu)} + P_{d+1}^{(n_\nu)} > P_{t_\nu}^{(n_\nu)}
  $$
  (with $P_0^{(n_\nu)} := 1$). Since $\{d - 1, d\}$ contains one even and one odd integer, both $G_{n'_\nu, m_\nu}^{(i_\nu)}(q, \sigma^{(n'_\nu)})$ and $C_{n'_\nu, m_\nu}^{(i_\nu)}(q, \sigma^{(n'_\nu)})$ exceed $P_{t_\nu}^{(n_\nu)} \to +\infty$. By Corollary 7.1(1), the infimum is $0$ and the supremum is $+\infty$, so no size-uniform bounds exist.

**Step 3 (Unconstrained subset shocks and bounded-dispersion shocks along the sequence).** Fix $g > 1$ (respectively, $0 < g_{\min} < g_{\max}$ with $\Delta = g_{\max}/g_{\min} > 1$).
- *($\Leftarrow$)* If $S_{\sup} < \infty$, then for every $n, m \ge 2$ and $i \in [n]$ (with $k = \min(n, m) \le n$), $r_{(u)}^{(-i)} \le r_{(u)}^{(n)}$ gives
  $$
  L_k^{(i)}(\sigma^{(n)}) = \sum_{t=1}^{k-1} \prod_{u=1}^t r_{(u)}^{(-i)} \le \sum_{t=1}^{n-1} P_t^{(n)} = S_n \le S_{\sup} < \infty.
  $$
  By Corollary 7.1(2)–(3), unconstrained subset shocks stay in $(g^{-S_{\sup}}, g^{1 + S_{\sup}})$ and bounded-dispersion shocks stay in $(g_{\min} \Delta^{-S_{\sup}}, g_{\max} \Delta^{S_{\sup}})$.
- *($\Rightarrow$)* If $S_{\sup} = +\infty$, then for every $n \ge 2$, taking $n' := n + 1$, $m := n + 1$ (so $k = n + 1$), and $i := n + 1$ gives $r_{(u)}^{(-i)} = r_{(u)}^{(n)}$ for $1 \le u \le n$, hence
  $$
  L_{n+1}^{(n+1)}(\sigma^{(n+1)}) = \sum_{t=1}^n P_t^{(n)} > S_n.
  $$
  Thus $\sup_{n, m, i} L_k^{(i)}(\sigma^{(n)}) = +\infty$, so by Corollary 7.1(2)–(3) both shock families have infimum $0$ and supremum $+\infty$.

**Step 4 (Persistence of size-uniform boundedness under finitely many buyers with $\sigma_u \le \frac{1}{2}$).** Suppose $\limsup_{u \to \infty} r_u < 1$, and pick $\theta \in (\limsup_{u \to \infty} r_u, 1)$. Then $F := \{u \ge 1 : r_u > \theta\}$ is finite of size $s := |F|$ (containing in particular all buyers with $\sigma_u \le \frac{1}{2}$, i.e., $r_u \ge 1$). Set $R := \max(1, \max_{u \in F} r_u) < \infty$ (taken as $1$ if $F = \emptyset$) and $\Pi := \prod_{u \in F} \max(r_u, 1) \le R^s < \infty$. For every $n \ge 2$:
- if $1 \le t \le s$, then $P_t^{(n)} \le R^t \le R^s$;
- if $t > s$, then at most $s$ factors in $P_t^{(n)}$ belong to $\{r_u : u \in F\}$ while the remaining at least $t - s$ factors are at most $\theta$, so $P_t^{(n)} \le \Pi \, \theta^{t - s}$.

Consequently, for every $n \ge 2$,
$$
S_n = \sum_{t=1}^{n-1} P_t^{(n)} \le s R^s + \sum_{t=s+1}^{n-1} \Pi \, \theta^{t - s} \le s R^s + \frac{\Pi \, \theta}{1 - \theta} < \infty.
$$
Hence $S_{\sup} < \infty$, and both unconstrained subset shocks and bounded-dispersion shocks stay uniformly bounded over all $n, m \ge 2$ and $i \in [n]$. $\square$
