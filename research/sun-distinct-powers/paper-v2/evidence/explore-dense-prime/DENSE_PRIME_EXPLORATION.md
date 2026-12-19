# Kourovka 20.100 · the dense-prime matching premise

**Phase-one research report, 2026-12-18. Status: paper proofs and reproducible finite experiments; no new Lean claim.**

## 结论先读

- **无外部深定理的定量区间**：记 \(k=|I|=|X|,\ q=p-1,\ t=q-k\)。当 \(k\ge 2^{10000},\ p<2^{21}k,\ t\ge q k^{-1/1000}\) 时，对**任意**合法区间和任意 \(X\) 存在完整无碰撞匹配。特别地，这覆盖每个固定密度 \(k/q\le1-\epsilon\) 的所有充分大实例。证明在下文给出，包括吸收步骤和近完美匹配的概率论证，不调用 MP、KKKO、彩虹匹配定理、Pippenger–Spencer 或未解释的“随机贪心能补齐”。
- **近满端的独立结果**：任意素数的单洞 \(t=1\) 有显式分式线性构造。若 \(p=2h+1\) 且 \(h\ge5\) 也是素数，则任意两侧各挖 **2 或 3 个洞** 都有完整匹配；不要求行侧为区间、两侧同位置、或 \(h\equiv3\bmod4\)。不存在“已证无穷多个安全素数”的推论。两洞还有适用于合数 \(h\) 的明确条件。
- **逆区间极端样本**：若 \(X=zI^{-1}\) 且 \(a+b\ne0\bmod p\)（\(a,b\) 是 \(I\) 两端），反序配对就给出无碰撞满匹配，哪怕一个颜色出现整整 \(k\) 次。对称区间不享受这条公式；只改一列也可能迫使重新配对。
- **未闭合**：一般素数、任意列集、\(2\le t<q k^{-1/1000}\) 中除本文所列切片以外的情形。最外层的 \(\exists K\) 允许不处理有限小 \(k\)，但这个缺口含任意大的 \(k\)；不能说原接口已删除。\(2^{10000}\) 是本报告第一条的阈值，不是孙猜想的全局阈值。
- 第五节单独审计全局阈值的接线。已有 `eventual_of_dense` 的证明体仍通过 `Classical.choose` 取小块界；独立模块中已有显式替代，有了**完整**的显式 \(K\) 才能接出保守可计算的全局 \(N_1\)。

### Conventions and prior art

Put \(G=\mathbf F_p^\times,\ q=|G|=p-1\), \(I=[r+1,r+k]\) with \(r\ge0,\ r+k<p-1\), and \(X\subseteq G,\ |X|=k\). Color \(I\times X\) by the product. A rainbow perfect matching is exactly the stated permutation, regardless of how the input enumerates \(X\). When \(t=q-k\), the omitted rows are \(\{1,\ldots,r\}\cup\{-1,\ldots,-(t-r)\}\), \(0\le r<t\). Quotients and density statements below distinguish \(q\) from \(p\).

The general abelian subsquare theorem is Theorem 1.4 of [Müyesser–Pokrovskiy, *Invent. Math.*](https://link.springer.com/article/10.1007/s00222-025-01328-x). [Montgomery–Pokrovskiy–Sudakov](https://people.math.ethz.ch/~sudakovb/rainbow-decompositions.pdf) give substantial earlier rainbow-matching results. Those works are **context, not assumptions** in the proofs below. Random reservoirs, the nibble, Fourier completion, and cyclic near-transversals are established techniques; no claim of priority for a method or theorem is being made. The preceding local report used a line-load LLL up to about \(k/q<1/16\) on paper and had limited two-hole cases. What follows is not an improved numerical constant in that LLL.

## 1. Bulk theorem: all but a polynomially thin boundary layer

**Theorem A (independent paper proof).** If \(k\ge2^{10000}\), \(p<2^{21}k\), and \(q-k\ge q k^{-1/1000}\), every \(I,X\) as above have a rainbow perfect matching. In fact the arithmetic is only used in §1.1; §§1.2–1.5 apply to any proper \(k\times k\) array having the same bound on the count of large color classes.

Write \(g=k^{-1/1000}\le2^{-10}\), \(\ell=\log(1/g)\); thus \(k=g^{-1000}\). Constants are deliberately generous. In this section powers such as \(g^9\) are powers of this small positive real, not powers in the field.

### 1.1 The interval permits discarding almost all near-saturated colors

Let \(F(z)=|\{(i,x):ix=z\}|\). The mean is \(k^2/q\le(1-g)k\). Orthogonality on the finite cyclic multiplicative group gives
\[
\sum_{z\in G}(F(z)-k^2/q)^2
 =\frac1q\sum_{\chi\ne1}|\widehat {1_I}(\chi)|^2|\widehat {1_X}(\chi)|^2
 \le k p(1+\log p)^2 .
\]
For completeness: with unnormalized transforms both identities (convolution and Parseval) follow by summing geometric series over the \(q\)-th roots of unity. Cyclicity here is elementary: in the finite abelian group of field units an element of the exponent order exists by multiplying elements of maximal prime-power order; \(T^e-1\) has at most \(e\) roots, hence that exponent is \(p-1\). Extend a nontrivial \(\chi\) by zero at 0. Its nonzero additive Gauss sums have modulus \(\sqrt p\): in the squared modulus substitute \(u=av\); the inner sum over \(v\ne0\) is \(p-1\) if \(a=1\), otherwise \(-1\). The zero-frequency sum is zero. Additive inversion and the geometric progression formula now give \(|\widehat{1_I}(\chi)|\le\sqrt p H_{\lfloor p/2\rfloor}\): for frequency \(1\le |j|\le p/2\), the short progression has modulus at most \(p/(2|j|)\) since \(\sin(\pi|j|/p)\ge2|j|/p\). This proves the stated inequality without a character-sum black box.

Discard from the **main matching only** the high colors \(H=\{z:F(z)>(1-g/2)k\}\). Then
\[
 |H|\le\frac{4p(1+\log p)^2}{g^2 k}\le g^2 k .
\]
For the numerical inequality use \(p<2^{21}g^{-1000}\), \(\ell\ge10\log2\): \(4\cdot2^{21}(1+21\log2+1000\ell)^2\le e^{10\ell}\) already at the left endpoint and the exponential grows faster thereafter. In particular a possible \(F(z)=k\) never requires a false pointwise pseudorandomness assertion.

**Elementary tail estimates used below.** For independent Bernoulli trials, \(\Pr(S<\mu/2)\le e^{-\mu/8}\), \(\Pr(S>2\mu)\le e^{-\mu/3}\), by Markov on \(e^{\pm\lambda S}\) and \(\prod(1-p_i+p_i e^\lambda)\le \exp((e^\lambda-1)\mu)\). For a function of independent Bernoulli trials with flip effects bounded by \(b_i\), \(b=\max b_i\), \(V=\sum p_i(1-p_i)b_i^2\), its two-sided deviation probability at distance \(t>0\) is at most
\[
 2\exp[-\min(t^2/(4V),\,t/(2b))].
\]
Indeed, exposing trials in order gives centered conditional increments of size \(\le b\) and variance \(\le p_i(1-p_i)b_i^2\) (the two possible conditional expectations differ by at most \(b_i\)). For \(|\lambda|b\le1\), \(e^u\le1+u+u^2\) yields the exponential moment bound \(e^{\lambda^2V}\) by induction. Choose \(\lambda=\min(t/(2V),1/b)\) and use the negative sign for the other tail. Degenerate constant variables cause no difficulty.

### 1.2 Reserve a rainbow matching capable of deterministic repair

Put \(\beta=g^2\). Independently reserve each color with probability \(\beta\), obtaining \(B\). There is an outcome with both properties:

1. Each row or column has at most \(2\beta k\) reserved entries.
2. For each anchor row \(a\) and column \(b\), at least \(\beta^2 k^2/2\) cells \((u,v)\) have \(u\ne a,v\ne b\), with the two cross-colors at \((a,v),(u,b)\) **distinct and reserved**, and the old color at \((u,v)\) **not reserved**.

For (1), the \(k\) entries of a line have different colors; use the binomial bound and a union bound over \(2k\) lines. For (2), all but at most \(3k\) cells give three different colors and distinct endpoints (the cross-color equality rules out at most one \(u\) per \(v\)). The mean eligible count is at least \((k^2-3k)\beta^2(1-\beta)\ge3\beta^2 k^2/4\). A color flip can affect at most \(3k\) tests, and the sum of all flip bounds is at most \(3k^2\) (count the three colors in each eligible triple). Thus \(V\le9k^3\); the failure probability per anchor is at most \(2e^{-\beta^4 k/600}\). The union bound for all anchors and lines is less than one for \(k=g^{-1000}\). Fix such a \(B\).

Draw \(h=\lfloor g^5 k\rfloor\) independent uniform cells **with replacement**. For every anchor, at least \(\beta^2 h/4\) of these are eligible, except with total probability at most \(k^2 e^{-\beta^2 h/16}\). Delete *every* draw sharing its row, column or color with another draw. The expected number deleted is at most \(3h^2/k\), by counting unordered pairs twice (probability \(\le3/k\); a color occurs at most \(k\) times). By Markov the chance of deleting more than \(\beta^2 h/8\) is \(\le24g\). These failure probabilities sum to less than one. Also delete every draw whose own color is reserved; this never deletes an eligible opportunity. The remaining \(M_0\) is a rainbow matching of size \(s\le h\), with no own color in \(B\), and **every anchor has at least \(g^9k/16\) compatible edges of \(M_0\)**. This simultaneous quota, not independence between different anchors, is what is needed.

### 1.3 Main board: an exact regular factor and a harmless regularizer

Remove the endpoints and colors of \(M_0\), colors \(B\), and colors \(H\). The remaining balanced bipartite graph has \(n_0=k-s\) rows and columns, with at most \(f=\lceil4g^2 k\rceil\le5g^2k\) missing cells **per remaining line**. Endpoint removals are already accounted for in \(n_0\). It contains a spanning \(D\)-regular bipartite subgraph, \(D=n_0-2f\ge(1-g/2)k\).

Here is a cut proof. With \(S,T\) row and column subsets, put \(u=|S|\le v=|T|\) after interchanging the sides. We need \(e(S,T)\ge D(u+v-n_0)\) if \(u+v>n_0\). Write \(a=n_0-v\le n_0-u\). The available lower bound \(u(v-f)\) minus the desired quantity is \(a(n_0-u-2f)+uf\), nonnegative for \(u\le n_0-2f\); otherwise \(a\le2f\) and \(u\ge4f\) since \(f\le n_0/6\). The cut criterion is just the elementary unit-capacity augmenting-path argument: capacities \(D,1,D\) on source→rows→columns→sink; if the integer flow is not full and there is no augmenting path, reachable vertices give a contradicting cut. Select the capacity-one edges in a full integral flow.

View every selected cell as a triple (row, column, color). The hypergraph is linear (a pair of vertices belongs to at most one edge), uniform of rank 3, has regular rows/columns of degree \(D\), and every color degree is at most \(D\) by the discard in §1.1. Here is an explicit completion to a \(D\)-regular linear hypergraph with **no artificial edge at the original rows/columns**. Take \(3P\) disjoint copies indexed by \((i,j)\in C_3\times C_P,\ P=2D+1\). For each original vertex \(v\) of deficiency \(d_v\), and each \(1\le a\le d_v\), add triples
\[
 \{v_{0,j},v_{1,j+a},v_{2,j+2a}\},\qquad j\in C_P .
\]
Each deficient clone gains exactly the missing degree. Two old copies never intersect; a new-old pair shares at most one vertex. Two fixed coordinates of a new triple determine the step \(a\) (2 is invertible mod \(P\)) and \(j\). Thus linearity persists. There are at most \(2^{25} k^2\) vertices, using \(q<2^{21}k\). In one fixed copy all rows and columns are now **protected vertices**: any incident edge is an original, admissible cell.

### 1.4 A self-contained quantitative near-perfect matching

On this regular hypergraph take \(\tau=g^{14}\), \(T=\lceil16\ell/\tau\rceil\), and target degrees \(d_i=D e^{-2\tau i}\). Start at \(i=0\). At phase \(i<T\), select every live edge independently with probability \(\rho_i=\tau/d_i\). Add **only isolated selected edges** to the matching. Discard every touched vertex, even those touched by intersecting selections; take the induced live hypergraph. Matches from different phases cannot intersect.

We detail the degree and waste estimates; skipping the intersecting-edge waste would falsely imply an arbitrarily good packing. Put \(\theta=g^{220}\), \(e_0=0,\ e_{i+1}=(1+8\tau)e_i+3\theta\). Throughout,
\[
 T\le g^{-16},\quad d_i\ge kg^{33},\quad
 e_i\le3\theta T e^{8\tau T}\le6g^{76}<0.1.
\]
Indeed \(D\ge k/2\), \(16\ell\le \tau T\le16\ell+\tau\). Call the history good if all degrees of live vertices have stayed within \((1\pm e_i)d_i\).

Fix any good history, live vertex \(v\), and condition on its surviving the next round. Precisely the incident trials were then zero; the others remain independent. For each \(vuw\), the two sets of remaining trials incident to \(u,w\) have total cardinality \(\deg(u)+\deg(w)-2\), without double counting by linearity. Its conditional survival probability is thus \((1-\rho_i)^{\deg(u)+\deg(w)-2}\). Relative to \(e^{-2\tau}\), its logarithm differs by at most \(2\tau e_i+3\tau/d_i\), using \(|\log(1-\rho)+\rho|\le2\rho^2\). Exponentiating (\(|e^x-1|\le2|x|\) in this range), then summing the \(\deg(v)\) terms, puts the conditional mean next degree within relative error \((1+5\tau)e_i+8/d_i\) of \(d_{i+1}\).

At most \(3d_i^2\) still-random trials can affect this degree: there are at most \(1.1d_i\) incident pairs of neighbors and at most \(2.2d_i\) relevant trials per pair. Each trial affects at most **three** summands because the neighbor pairs are disjoint away from \(v\). The variance proxy in §1.1 is at most \(27\tau d_i\le27d_i\). A deviation larger than \(\theta d_i\) has probability \(\le 2\exp(-\theta^2 d_i/128)\), including the linear tail branch. Dividing this deviation by \(d_{i+1}\) costs less than \(2\theta\), and \(8/d_i\le\theta\). This proves the stated relative-error induction for surviving vertices. Conditioning on survival does not affect the union bound: the event is “survives **and** has bad next degree.” In the entire process the bad-history probability is at most
\[
  2^{26}k^2 T\exp\big(-g^{-527}/128\big)<g^{14}.
\]
Here \(\theta^2d_i\ge g^{440+33-1000}=g^{-527}\); all displayed elementary inequalities hold already at \(g=2^{-10}\) and improve as it decreases.

For a particular live vertex in a good history the probability to remain untouched is at most \(e^{-0.9\tau}\). The probability of being touched but not covered by an isolated selection is at most \(4\tau^2\): sum over a selected incident edge and a different selected edge meeting it, with at most \((1.1d_i)(3.3d_i)\) ordered pairs. Thus the probability that a given protected row is missed by the final matching is at most
\[
 e^{-0.9\tau T}+4T\tau^2+\Pr(\text{bad history})
 \le g^{14.4}+4g^{12}+g^{14}\le g^{11}.
\]
This calculation may stop and declare failure on the first bad history; it never conditions on future good behavior to assert independence. By expectation some realization misses at most \(g^{11}k\) protected rows of the fixed copy. Restriction to that copy yields a rainbow matching on the main board, missing equally many columns. No general hypergraph matching theorem is invoked.

### 1.5 Deterministic absorption, and its limit

Pair the missing main rows and columns arbitrarily. For a pair \((a,b)\) take a fresh compatible reservoir edge \((u,v)\). Replace it with \((a,v),(u,b)\). This covers both new vertices and preserves the old covered vertices. The two new colors are different, in \(B\), and absent from the main matching and \(M_0\). After \(j\) repairs at most \(j\) reservoir edges have been used and \(2j\) reserved colors are no longer fresh. For a fixed anchor, each such color rules out at most one candidate through its row and one through its column (proper array and disjoint reservoir endpoints). Therefore at most \(5j\) candidates are blocked. Since \(5g^{11}k<g^9 k/16\), the simultaneous quota always suffices. This completes the proof of Theorem A.

**Why this does not secretly prove the last sliver.** If \(t\) is fixed, the arithmetic slack is of relative size \(O(1/k)\); the necessary reserve, typically \(g^5 k\) sampled edges and \(g^9k\) compatible switches per anchor in this proof, can have no chance of surviving with that parameter. The loss is not just the Gauss-sum constant or a missing decimal factor. The unrestricted cyclic table with zero holes really has no full transversal at even order (sum all row/column exponents versus sum all output exponents). Any single proof valid all the way to density one must detect a genuine defect such as a prescribed hole.

## 2. Very close to full density: explicit constructions

### 2.1 One hole for every prime

If the missing row is \(a\) and the missing column is \(b\) in \(G\), put \(f(w)=-ab/(w-a)\) for \(w\ne a\). The values are distinct and avoid \(0,b\) (the value \(b\) would require \(w=0\)). The outputs \(-ab\, w/(w-a)\) are distinct by cross multiplication since \(a,b\ne0\). No discrete logarithm or estimate enters. This works for arbitrary holes, so in particular for \(k=p-2\).

### 2.2 Two and three arbitrary holes when the group order is twice a prime

**Theorem B.** In the addition table of \(C_{2h}\), for odd prime \(h\ge5\), removing **any** two rows and two columns, or **any** three rows and three columns, leaves a rainbow perfect matching of the remaining square. Thus for any prime \(p=2h+1\) with \(h\ge5\) prime, every admissible interval and arbitrary \(X\) works for \(k=p-3,p-4\) as well. A cyclic-group isomorphism preserves addition/multiplication and distinctness; the existence proof does not require finding a discrete logarithm. We prove the stronger arbitrary row-hole version, not just the particular interval boundaries.

**Binary lift criterion.** For odd \(h\) use \(C_{2h}\simeq\mathbf F_2\times H,\ H=C_h\). Form projected triples \((u,v,u+v)\), possibly with multiplicity, so each row and column projection has the right degree (0,1,2), and output degrees are at most 2. Assign one parity bit to each incidence of a triangle with a resource (row, column, output). At a triangle the three incidence bits must xor to zero, enforcing the full group law; at any resource of degree two the two bits must xor to one, enforcing distinct lifts. At a degree-one row or column fix the unique surviving parity bit; at a degree-one output impose *no equation*. In the triangle/resource incidence graph each incidence is an edge variable. In a connected component these equations are consistent if a vertex is free, or, in a completely constrained component, if the sum of right sides in \(\mathbf F_2\) is zero. Indeed take a spanning tree, set the non-tree variables to zero, and solve for the edge to each successive parent; root the tree at a free vertex if present (other free vertices may be assigned right sides arbitrarily). The last constrained root equation, if any, holds by the sum condition. Ignore degree-zero resources. If all resources of a component have degree two, there are \(2e\) triangles and \(e\) resources of each type, where \(e\) is the number of its row fibers. Its right-side sum has parity \(3e\bmod 2\).

**Parallel affine layers and expansion.** In each layer take \((u,su+b,(1+s)u+b)\), where \(s,1+s\) are units. For intercepts \(b_0\ne b_1\) the full two layers have a bipartite graph on triangle copies \(H_+,H_-\); triangles are adjacent exactly when sharing a projected resource. The three shifts from plus to minus are
\[
 S=\{0,(b_0-b_1)/s,(b_0-b_1)/(1+s)\}.
\]
They are distinct. When \(d=(b_0-b_1)/s\) generates \(H\), every nonempty \(P\) with \(|P|\le h-2\) satisfies \(|P+S|\ge|P|+2\); likewise for \(-S\). Indeed if \(P\) has at least two runs around the \(d\)-cycle, \(P\cup(P+d)\) already suffices. Otherwise it is one interval of length \(e\); in a cyclic interval of length \(e+1<h\) the only translates of this \(e\)-interval wholly contained in it start at offsets 0 and \(d\). The third shift supplies one more point.

**Two holes, not both projected pairs repeated.** Denote row holes by \(\alpha,\beta\) and column holes by \(\gamma,\delta\), allowing repetitions of projections. Pair them so \(\alpha+\gamma\ne\beta+\delta\). If both pairings gave equality, oddness would imply both pairs repeated, contrary to the hypothesis. Choose \(s\ne0,-1\) such that \(b_0=\gamma-s\alpha\ne b_1=\delta-s\beta\). Over a prime field of order \(h\ge5\) at most one additional slope is excluded; if the row projections agree and the columns differ, none is excluded by intercepts. Puncture the plus triangle at \(\alpha\) and minus at \(\beta\).

The surviving triangle graph is connected: for a component with \(x,y\) surviving plus/minus vertices, if \(x,y\le h-2\) then \(y\ge x+1\) and \(x\ge y+1\) by expansion and the single deletion on each side. No component is one-sided (each vertex retains at least two neighbors). If a component contains all \(h-1\) survivors on one side it contains all on the other. The two distinct deleted output projections give two free outputs, so the graph lifts. This proof also works for composite odd \(h\) with \(\gcd(h,6)=1\) and \(\gcd(\beta-\alpha,\delta-\gamma,h)=1\): choose \(s\) modulo each prime \(\ell\mid h\) avoiding \(0,-1\) and the possible forbidden intercept-equality residue. If \(\beta-\alpha=0\bmod \ell\), the column difference is nonzero there. The CRT then gives \(s,1+s,b_0-b_1\) all units. The expansion proof needs only the single generator \(d\), not a prime modulus.

**Two holes, both pairs repeated.** Translate projected row and column holes independently to zero (these translations do not affect the question). Use slopes \(2,-2\) with intercept zero; both layers are valid when \(\gcd(h,6)=1\). Delete row 0 in both layers. Every nonzero resource has degree two. Starting at a row \(u\), a shared column followed by a shared row reaches \(-u\); hence the row set of each component is closed under negation and has even size, because \(h\) is odd and 0 has been removed. The parity criterion proves existence. This also proves the repeated/repeated composite-\(h\) case independently of the coprimality-of-differences condition above.

**Three holes, generic arrangements.** The projected row and column holes have shape D (three distinct) or R (a repeated projection and a different one). First try to pair holes so two pairs of distinct rows/columns lie on an affine line of slope \(s\ne0,-1\), and the remaining pair is strictly off that line. Then use parallel layers with the intercept of this line and that of the remaining pair. Delete two triangles on the former (minus) and one on the latter (plus). There cannot be a component with no free output. For all its outputs to have degree two, they must pair its plus/minus triangles one to one; so it has the same positive number \(x\le h-2\) of each kind. Its minus vertices originally have at least \(x+2\) distinct plus neighbors; only one plus was deleted, contradicting the component's \(x\) surviving plus vertices. The binary lift criterion finishes, even if the deleted output projections were not all distinct.

Here is why the required pairing exists apart from one explicitly treated exception.
- D/D: choose the leftover row not the midpoint of the other two (all three being midpoints would imply \(3d=0\) for a nonzero row difference). Among the three columns choose two whose difference is not plus or minus the difference of those two rows: otherwise translating one to zero would force a 3-cycle in a step of order \(h\ge5\). Either orientation of those two columns gives a nonzero slope not equal to \(-1\). The two interpolated values at the third row differ precisely because it is not the midpoint, so at least one of them avoids the remaining column.
- R/D or D/R: place the two distinct projections on the repeated side into the pair on the line and choose two distinct opposite projections. Swapping the pairing negates its nonzero slope, so one orientation avoids \(-1\). The remaining pair is necessarily off the line, by the repeated row with different column or the injectivity of the line at a repeated column with different row.
- R/R: write the projected holes \((\alpha,\alpha,\alpha+d)\), \((\gamma,\gamma,\gamma+e)\) for nonzero \(d,e\). Use the line through \((\alpha,\gamma+e),(\alpha+d,\gamma)\); the remaining point \((\alpha,\gamma)\) is off it. Its slope \(-e/d\) works unless \(d=e\).

**The only exception to the construction, not to the theorem:** R/R with \(d=e\). Translate to \(\alpha=\gamma=0\). Use layers of slopes \(-3,+1\), intercepts zero; puncture both at 0. The nonzero resource fibers are all double. A shared output connects \(u\) to \(-u\) since the output slopes are \(-2,+2\); shared rows identify the two copies, so every component again has an even number of row fibers and is consistent. Delete in addition the triangle of the *slope \(+1\)* layer at row \(d\). This realizes the remaining row and column holes at \(d\). The affected triangle-graph component stays connected upon this one deletion: in a connected cubic bipartite multigraph, each resulting component has a positive number \(b\) of edges to the removed vertex, with \(b=3(\#\text{opposite side}-\#\text{same side})\). Their sum is 3, hence only one component remains. It has a free output at \(2d\), so the surviving row/column bits there can be prescribed arbitrarily. All unaffected components still have even syndrome. This completes Theorem B.

**Why this is not a proof for four holes or arbitrary \(p\).** With two deletions on *each* layer, an expansion lower bound of +2 does not rule out a balanced component with no free output. Also two separately prescribed pairs per layer cannot generally be put on parallel lines. For \(4\mid q\), the 2-primary factor of the cyclic group is not a parity direct factor with an odd complement: the above \(\mathbf F_2\times H\) construction does not apply. Neither obstruction is a counterexample.


## 3. The inverse-interval obstruction is genuine for frequency, not necessarily for matching

Let \(I=[a,b]\), \(s=a+b\bmod p\), and suppose \(X_0=zI^{-1}\), \(z\ne0\). Then \(F(z)=k\), the largest possible. If \(s\ne0\), however, reversal
\[
 f(w)=z/(s-w)
\]
is a bijection \(I\to X_0\); its colors \(zw/(s-w)\) are distinct because equality at \(w,u\) gives \(zs(w-u)=0\). Its color image is exactly \(sX_0-z\). Thus estimates asserting that *every* color has noticeable slack are false, yet the maximally concentrated example has a simple solution on all nonsymmetric intervals.

For the symmetric intervals \(s=0\) this particular construction is constant. In all intervals the successor rule \(w\mapsto z/(w+1)\) on \(a\le w<b\) is a matching of size \(k-1\) with distinct colors (cross multiply; all denominators are nonzero on that domain). The unused row is \(b\) and unused column \(z/a\); assigning that column without changing anything else can repeat a color. For \(p=7,I=[2,5],z=1\) the wrap repeats \(-1\). Replacing \(j\) columns in \(X_0\) leaves a matching of at least \(k-j\) in the nonsymmetric case and \(k-1-j\) in general, simply by deleting entries with unavailable columns. These are not full matching theorems. For a single replacement \(x'\) with forced leftover row \(w\), keeping all other reversal assignments succeeds exactly when \(w x'\) avoids the retained colors in \(sX_0-z\). There are explicit failures requiring a switch; see §4.

The holes themselves also exhibit a parity invariant even if Fourier fluctuations are tiny: a full transversal in \(C_q\), \(q\) even, would have total output equal both to \(2\sum_{u\in C_q}u=0\) and \(\sum_{u\in C_q}u=q/2\). For near-full partial matchings the total of the missing colors, not just their number, must instead balance the prescribed missing rows and columns. A reserve worked at bulk densities; it cannot replace accounting for those missing colors at constant defect. Parity-lift fibers and Möbius switching are two distinct ways this obstruction can be removed.

## 4. Reproducible finite checks (evidence, not proofs)

Run **`python -B replay.py`** in this directory; all three independent deterministic script families are replayed and their counts are written to `RESULTS.json`. Only Python's standard library is required. The witness check in the hole scripts converts the parity/base representation to a single integer modulo \(2h\), checks exactly the allowed rows and columns, recomputes all sums, and requires their cardinality to equal the matching size. It does not reuse the incidence solver's parity equations as an oracle. No primality assumptions above were inferred from search.

| Family | Coverage and output |
|---|---|
| Literal multiplicative matching | Exhaust all legal intervals of \(k\ge3\) and all \(X\) of the same cardinality for \(p=5,7,11,13\): respectively 4, 96, 4,660, 23,772; **28,532** verified witnesses. |
| Exact inverse rule | Up to \(p\le73\): 14,995 nonsymmetric intervals satisfy full reversal; successor gives \(k-1\) on all 15,301 tested intervals. Last-to-first wrap fails 5,751 times, not a failure of existence. |
| Perturb one inverse column | 1,867 exact small perturbations at \(p=7,11,13\): 1,043 extend with other pairs fixed and **824 require some reassignment**. Independent exact search finds a full matching for all. |
| Color counts | 270 exact histograms (random, inverse, one-column modified). At \(p=257,k=128,r=0\), the common mean is 64. Distinguished-color counts 66/128/127, maxima 76/128/127; sums of centered squares 3,928/11,840/11,248. |
| Nibble and regularizer unit checks | 576 exhaustive conditional degree cases on an order-three model give exact mean \(243/256\); 162-vertex regularization test: 216 triples, all degrees 4, max codegree 1. This checks identities in §1, not that the asymptotic bound is “empirically proven.” |
| Two holes | **39,469** actual witnesses in \(C_{2h}\) across \(h=5,7,9,11,13,15,17,19,21,23,25,29,31,35,41,53\); 859 normalized pairs outside the implemented construction are not counterexamples. |
| Three holes | **21,220** actual witnesses in \(C_{2h}\): all pairs of translation-orbit representatives at \(h=5,7,11,13\) (144, 676, 4,900, 10,000), plus 1,100 seeded cases each at \(h=17,23,29,41,53\). Both generic and exceptional lifts exercised. |

Helper files: `dense_checks.py`, `two_hole_lift.py`, `three_hole_lift.py`, `replay.py`; machine-readable output `RESULTS.json`. The code sometimes finds witnesses even when the sufficient conditions for the composite-\(h\) corollary do not apply. Do not confuse those finite witnesses with a theorem for all composite \(h\).

## 5. Does an explicit dense threshold automatically give an explicit global threshold?

**No, not just by invoking the extant proof unchanged. Yes, after a specific elementary rewire with an already available explicit bound, *if* the entire dense premise is eventually proved with explicit \(K\).**

Read-only source audit:
1. `explore-mp-bypass/ReducedPremiseMain.lean`: `prime_of_dense` uses \(\max(K,2^{30})\) for the sparse-prime theorem; `eventual_of_dense` simply applies `eventual_of_prime`.
2. `explore-mp-bypass/ReducedPrimeOnly.lean`: `eventual_of_prime` defines `B k` for \(3\le k\) with `Classical.choose (hsmall k hk)` from the localized characteristic-zero proof, then takes the supremum over `Finset.range cutoff` with the composite cutoff \(2^{23}\). A finite supremum of *unspecified* values is mathematically fine but is not a numerical bound. `MainAssembly.asymptotic_of_finite_part` does not add a second non-explicit analytic threshold; it carries the chosen \(N\) through to arbitrary groups.
3. In the read-only independent development, `ExplicitSmallBound.lean` defines and proves monotone
\[
 B(m)=(2m)^{m^3+m^2+2m}.
\]
`ExplicitBoundComplete.lean:explicit_shifted_matching` applies to every \(d\) (not only composite \(d\)) and to arbitrary distinct residues \(x\), provided \(3\le m,\ B(m)<\operatorname{minFac}(d)\) and the shifted coefficients are units. These are precisely available for the small-class part.
4. **Conditional explicit recipe:** take \(C=\max(3,K,2^{30})\) and, conservatively, \(N_1=B(C)\). For each smaller class \(3\le k<C\), global \(n\ge N_1\) and \(\operatorname{minFac}(d)>n+1\) imply \(B(k)\le B(C)<\operatorname{minFac}(d)\). Existing coefficient coprimality and the explicit lemma replace the `Classical.choose` case; the large classes are handled by the composite/sparse/full-dense cases. The specialized pair and infinite-order allocation is unchanged. No assertion of efficiency, novelty priority, existing source modification, or unconditional explicit value follows. The elementary proofs in this report **do not** provide the still missing full \(K\).

## 6. Next formalization plan and stop condition

**Small constructive targets first.** Encode the one-hole and nonsymmetric-inverse Möbius injections and successor \(k-1\) matching using field cancellation. For Theorem B: prove the general connected incidence-graph XOR solver by a tree induction; separately prove a cyclic-run expansion lemma, the cubic bipartite puncture lemma, and that negation pairs nonzero base fibers. Then compose affine layers, the double/repeated cases and the \(D/R\) classification. No external theorem about full transversals is needed.

**Theorem A has a mathematical blueprint, not a ready-made Lean proof.** Suggested dependency order:
1. Finite character orthogonality, Gauss sums and interval Fourier completion; include the precise prime-field transform normalization.
2. Finite product Bernoulli measures, conditional bounded differences and joint reserve selection. Avoid general measure-theoretic martingales if simpler: induct finite trials and multiply finite exponential moments.
3. Unit-capacity augmentations or bipartite integral-flow factor, linear-hypergraph cloning, exact neighbor incidence counts.
4. Prove the probability of losing any degree invariant by induction on the first bad time; separate the protected-row loss probability from the global-good-history event. Use rational exponent-safe versions of all displayed slack estimates if desirable without changing the theorem.
5. Deterministically absorb the unmatched rows; translate a finite-set matching to the permutation of the input enumeration. Handle \(p\) versus \(p-1\), the cutoff, and the inverse branches in regression tests.

The constructive branch is much smaller than the finite probabilistic engine. Neither is a one-line import or an existing Lean receipt. For the remaining band \(2\le t<q k^{-1/1000}\) away from the proved slices, a concrete open combinatorial target is a bounded trade which places a prescribed hole pair without spoiling previous holes, including the parity/carry obstruction for \(4\mid q\). The expansion proof above explains exactly why its first \(2+2\) puncture analysis is insufficient. A pointwise-superuniform color bound, or a successor wrap assumed to work for all \(X\), is ruled out explicitly. No claim for every \(k\), no global explicit \(N_1\), and no formal verification of this phase is made.

**Execution boundary:** all newly written scripts, data and this report are in `explore-dense-prime/`. No local Lean/Lake, no cloud compile or Colab command, no public release. Phase one ends with this report.

