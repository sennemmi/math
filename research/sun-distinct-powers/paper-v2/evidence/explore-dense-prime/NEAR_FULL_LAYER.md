# Kourovka 20.100: entering the nearly full layer

**Phase 2, 2026-12-18. Paper mathematics and small exact witness checks, not a Lean verification. No publication.**

## Result and limits

Write \(q=p-1,\ k=q-t,\ L=\log q\) (natural logarithm). Let \(I\) be a nonzero length-\(k\) interval of residues mod \(p\), \(X\subseteq\mathbf F_p^\times\) an arbitrary \(k\)-set, color \(I\times X\) by multiplication.

**Theorem N (self-contained partial result).** If \(k\ge 2^{10000}\) and
\[
       2^{100}\sqrt q\,L^{3/2}\ \le\ t\ <\ q\,k^{-1/1000},
\]
there is a rainbow perfect matching. The 2-adic valuation of \(p-1\) is unrestricted. The result is uniform in \(X\), including very close approximations to \(zI^{-1}\). The old bulk proof started at the right-hand endpoint. In particular the new bound beats \(q^{1/2+\epsilon}\) asymptotically for every fixed \(\epsilon>0\); it does **not** prove \(t\ge\sqrt q\).

Two features pay for the improved exponent. A near-transversal given by a single fractional linear function provides a regular two-edge reservoir, and one can choose repairs for *all* the unmatched pairs simultaneously. An equalized partial matching has a square-root, rather than power-density, loss; the normalization in §4 is essential. §§1–5 give the paper proof, including probability estimates. We also give small-hole constructions in §6 including cases of \(4\mid q\).

**Open:** arbitrary column holes below the stated threshold outside the special slices. Even all fixed two-hole cases for arbitrary sufficiently large primes have not been proved here. We do not announce the removal of the dense-prime premise or a combined global threshold. Constants were rounded upwards rather than optimized.

## 1. Color slack, and a deterministic one-hole scaffold

Put \(G=\mathbf F_p^\times,\ g=t/q,\ \eta=2^{-14},\ \alpha=2\eta,\ \beta=g/256\). Thus \(g<2^{-10},\ k>.999q\). Write \(F(z)\) for the number of cells of color \(z\). Complementation of each of the two \(q\)-element lines gives the identity
\[
 F(z)=q-2t+(1_{G\setminus I}*1_{G\setminus X})(z),\quad
 \overline F=k^2/q.
\]
Multiplicative convolution is unnormalized. For nontrivial multiplicative characters the transform of the interval complement is minus the transform of the interval. Finite-character orthogonality and Parseval give
\[
 \sum_z(F(z)-k^2/q)^2\le t\,p(1+\log p)^2.
\]
Here is the character-sum input in brief. Finite-field units are cyclic: in an abelian group one can combine the maximal prime-power orders to obtain an element of the exponent order \(e\), and \(T^e-1\) has at most \(e\) roots. Character orthogonality now follows from a geometric sum. Extend a nontrivial multiplicative character by zero to the field. Its nonzero additive Fourier coefficients have modulus \(\sqrt p\): in the squared sum put \(x=uy\) and sum the additive character over \(y\ne0\), giving \(p-1\) when \(u=1\) and \(-1\) otherwise. Additive Fourier inversion of the interval and the geometric series bound \(p/(2|j|)\) for \(0<|j|\le p/2\) yield \(\sqrt p H_{\lfloor p/2\rfloor}\). Parseval on the *size-\(t\) complement* gives the displayed variance. Consequently
\[
 H=\{z:F(z)>k-t/2\},\qquad |H|\le 100qL^2/t\le t/1000.                       \tag{1}
\]
Indeed \(k-t/2-k^2/q=t(k/q-1/2)>.49t\). We discard \(H\) from the main packing only.

Fix any omitted row \(a_0\) and column \(b_0\). Over the field choose
\[
 v=f(u)=-a_0b_0/(u-a_0),\qquad u\in G\setminus\{a_0\}.
\]
This misses \(b_0\) in the column, and \(u f(u)\) is injective (cross multiply). After retaining only rows of \(I\) and columns of \(X\) this is a rainbow scaffold \(M^\circ\), with \(s^\circ\ge q-1-2(t-1)\ge q-2t\). Its three lists of coordinates are injective. For any nonzero \(A,B\), the equality \(A f(u)=uB\) holds for at most **two** indices: it is a nonzero quadratic. This simple transversality of the scaffold is used below, not any assumed pointwise independence of \(I\) and \(X\).

Independently assign each scaffold edge label \(1,2,\varnothing\) with probabilities \(\eta,\eta,1-2\eta\). The two selected submatchings are \(M_1,M_2\); their union is \(M_0\). Independently label each color \(1,2,3,\varnothing\) with probabilities \(\beta,\beta,\beta,1-3\beta\). Let \(B_i\) consist of colors labeled \(i\) but **not** owned by any edge of \(M_0\). Distinguish independent raw labels and these trimmed pools. Actual pools are disjoint and avoid all old matching colors.

## 2. Switch counts and the simultaneous allocation

Fix anchors \(a\in I,\ b\in X\). An admissible handle consists of two selected edges 
\[
  (u,v)\in M_1,\quad (s,y)\in M_2,\qquad
    av\in B_1,\quad uy\in B_2,\quad sb\in B_3.                             \tag{2}
\]
Replacement by \((a,v),(u,y),(s,b)\) gains one matched pair whenever \(a,b\) are uncovered. Handle colors are distinct by their labels. We require the following simultaneous estimates:
* For each \(a\), at least \(\eta\beta k/4\) first edges have \(av\in B_1\).
* For every fixed \(u,b\), the number of second edges with \(uy\in B_2,sb\in B_3\) is between \(\eta\beta^2 k/4\) and \(4\eta\beta^2 k\). For every \(a,y\) the analogous first count with \(av\in B_1,uy\in B_2\) satisfies the same bounds.
* For each \(a,b,z\) there are \(\le4\eta^2\beta^2 k\) pairs of edges in (2) with \(uy=z\).

Proof of the first two assertions. In the two-test sum over one scaffold edge indexed by \(s\), coincidence of \(u f(s)\) and \(s b\) excludes at most two indices by the quadratic. Equality of a demanded color with the candidate's own color \(s f(s)\) excludes at most two more (\(s=u\) or \(f(s)=b\)). For each other candidate the expectation is at least \(\eta\beta^2(1-\alpha)^2\): require its own edge label, its two raw color labels, and that the scaffold owners, if present, of these two distinct new colors were not selected. The upper expectation is \(\eta\beta^2\); impossible exceptional coincidences contribute zero. Thus mean is between \(.99\eta\beta^2k\) and \(1.01\eta\beta^2k\). The argument for first edges interchanges the roles and uses \(a f(u)=uy\); for one test use \(\beta\) instead of \(\beta^2\).

For the third assertion, \(uy=z\) determines the second index from the first, and conversely, on the possible pairs (by injectivity). Drop the constraints involving \(B_2\) and the owner trimmings for this *upper* bound. Ignore coincident candidate indices or coincident end-colors (they could not be admissible). Each remaining indicator asks for two independent specified edge labels and two independent specified color labels, giving \(\eta^2\beta^2\).

To see concentration, within any one of these sums a witness uses at most five independent categorical variables. A given variable appears in at most three indicators: injectivity applies separately to each role (the candidate index and the two possible owner roles, or the two raw colors). For the last sum, each of its two index/endpoint-color maps is injective separately. A graph joining possibly dependent indicators therefore has maximum degree at most 15 and can be greedily colored in \(D=32\) colors, independent within each class. If \(S\) is the count and \(\mu\) its mean, weighted arithmetic-geometric mean (or Hölder) applied to the \(D\) independent-within-class products gives
\[
 {\mathbb E}e^{\lambda S}\le \exp((e^{D\lambda}-1)\mu/D)
\]
also for negative \(\lambda\). Markov with \(D\lambda=\pm\log 2\) implies failure of any one of the displayed relaxed quotas is at most \(2\exp(-\eta^2\beta^2 k/256)\) (for the last quota one only uses the upper mean). A union bound over fewer than \(8q^3\) tests fails with probability less than \(1/100\): \(\eta^2\beta^2 k\ge 2^{-45}t^2/q\ge 2^{155}L^3\). Fix all these quotas jointly with §3.

There are at least \(\eta^2\beta^3 k^2/16\) admissible handles per anchor pair. Under its uniform handle distribution every individual old edge or new color has probability at most \(100/(\eta\beta k)\) of being used: a specified first edge (or first color, which determines that edge) admits at most \(4\eta\beta^2 k\) second edges; last edges/colors are symmetric; a middle color has the third quota above. Five resource types suffice since old edges across both pools are pairwise disjoint in row/column/color; the new colors come from disjoint pools.

For \(\nu\) disjoint uncovered row-column pairs choose their handles independently. Two choices conflict with probability at most \(P=500/(\eta\beta k)\) (condition on one), and this conflict event is independent of all events involving neither anchor. As long as
\[
                     \nu\le\eta\beta k/2^{15},                              \tag{3}
\]
the events can all be avoided: the dependency degree is \(d\le 2\nu\), so \(P\le x(1-x)^d,\ x=2P\), by \((1-x)^d\ge1-dx\ge1/2\). For completeness, induct on the number of previously excluded events to bound each next conditional event probability by \(x\). Discard its at most \(d\) neighbors from the conditioning; the numerator is at most \(P\) times the probability of excluding the nonneighbors by independence, the denominator is at least that latter probability times \((1-x)^d\) by induction. Multiplying the positive avoidance probabilities proves existence. Unlike the one-edge greedy switch, (3) allows a constant multiple of \(t\) defects, even when \(t/q\) is small.

## 3. Balancing the main board without losing its color slack

Remove row/column endpoints of \(M_0\), owned colors, raw tagged colors and \(H\). For ordinary rows/columns let \(\delta,\Delta\) be the minimum and maximum of the surviving degrees and put \(d_*=(1-\alpha)^2(1-3\beta)k\). One can choose the reservoir as in §2 so that
\[
 d_*-.003t\le\delta\le\Delta\le d_*+.003t,\qquad
 \deg(z)\le(1-\alpha)^2(k-t/2)+.003t
 \quad(z\text{ retained}),\qquad |M_0|\le q/100.                          \tag{4}
\]

Here is a derivation coping with the correlations between selected endpoints and owned colors. For a given row \(a\), compute its potential degree, whether or not that row itself will survive, by filtering columns and colors. A generic cell checks two distinct scaffold indices (owner of column and owner of color) for absence from \(M_0\), and checks the raw color is untagged. The expected contribution is \((1-\alpha)^2(1-3\beta)\). Either index may be absent from the scaffold on at most \(4t\) cells, since all three projections miss at most \(2t\) values. The two indices can coincide in at most one cell: its scaffold row must be \(a\). Each exceptional cell **increases** the expectation by at most \(2\alpha\), even if both indices are missing. The same proof works for columns. Deleting \(H\) later can cost at most \(|H|\) on a line. For a potential color degree filter its row/column endpoints only, irrespective of whether the color itself survives. The same estimate gives upper mean \((1-\alpha)^2 F(z)+2\alpha(4t+1)\); at most one coincident index now follows from injectivity of scaffold colors. For retained \(z\notin H\) use (1).

All potential degrees concentrate to \(t/1000\) simultaneously. Reveal the at most \(q\) selected/unselected and \(q\) raw tag/no-tag variables; one flip costs at most two on any fixed line or color. The same calculation applies to \(|M_0|\), whose mean is \(\le\alpha q\). The elementary bounded-differences estimate is \(2\exp[-\min(u^2/(4V),u/(2B))]\) with individual flip bounds \(B_i,\ B=\max B_i,\ V=\sum p_i(1-p_i) B_i^2\) for independent Bernoullis. To see this expose every trial, center its martingale increment; its possible conditional expectations differ by \(\le B_i\), giving variance \(\le p_i(1-p_i)B_i^2\). Use \(e^x\le 1+x+x^2\) for \(|x|\le1\), iterate and choose \(\lambda=\min(u/(2V),1/B)\) and its negative. Here \(V\le 8q\); at \(u=t/1000\), even the union over \(3q+1\) tests fails with probability \(<1/100\). Thus (4) holds jointly with §2. This calculation would fail if a generic endpoint/owner correlation were silently discarded.

Write \(N=k-|M_0|\), \(D=2\delta-\Delta\), an integer. From (4), \(D\ge d_*-.009t \ge .98k\ge 2N/3\). All retained color degrees are \(\le D\) since \(3\beta k\le 3t/256\) and \(\alpha=2^{-13}\).

**Dense factor lemma.** A balanced graph with those degrees has a spanning \(D\)-regular factor. It suffices to check cuts \(e(S,T)\ge D(u-a)\), where \(u=|S|\le |T|\) after transposition, \(a=N-|T|\), and \(u>a\). For \(u\le D\), the bound \(u(\delta-a)\) suffices because \(u(\delta-D)+a(D-u)\ge0\). For \(u>D\), \(a\le N-u\le u/2\); the bound \(\delta u-\Delta a\) suffices since \(\delta-D=\Delta-\delta,\ \Delta-D=2(\Delta-\delta)\). This cut criterion follows by sending integral units along source–row–column–sink residual paths with capacities \(D,1,D\); if flow is not full and no augmenting path exists, its source-reachable set yields a violating cut.

Make the kept cells into (row, column, color) triples; they form a linear triple system: pairwise intersections of distinct triples have size at most one. Rows/columns have degree \(D\); colors have degree at most \(D\). Regularize as follows: take \(3(2D+1)\) disjoint copies indexed by \((i,j)\in C_3\times C_{2D+1}\); for each vertex \(v\) of deficiency \(a_v\) and each \(1\le s\le a_v\) add all triples \(\{v_{0,j},v_{1,j+s},v_{2,j+2s}\}\). Each clone becomes \(D\)-regular; 2 is a unit modulo \(2D+1\), so two coordinates determine a new triple and linearity is preserved. No artificial edge touches a row or column. There are fewer than \(50q^2\) vertices. We need a good packing only on the protected rows of **one** fixed copy.

## 4. Equalized nibble with a square-root loss (proof, not a black box)

**Lemma.** Under the preceding size assumptions, the original board has a rainbow partial matching leaving at most \(2^{20}\sqrt{k}\,L^{3/2}\) rows (and the same number of columns) uncovered after the reservoir vertices were removed.

Let \(\tau=k^{-1/2}\), \(\gamma=e^{-\tau}\), \(s_i=e^{-i\tau}\), \(s_*=2^{16}\sqrt{L/D}\),
\(T=\lfloor\log(1/s_*)/\tau\rfloor\), so \(s_*\le s_T< e^\tau s_*\), \(T\le q\).
For \(0\le i\le T\) define tolerance \(e_i=1000\sqrt{L/(D s_i^2)}<.02\). Set \(d_0=D\), and for \(i<T\)
\[
 1-\rho_i=\exp[-\tau/((1+e_i)d_i)],\qquad
 d_{i+1}=d_i\gamma^2/(1-\rho_i)^2.                                         \tag{5}
\]
In particular \(D s_i^2\le d_i\le 2D s_i^2\): log of the extra factor is \(\sum_{j<i}2\tau/((1+e_j)d_j)\le (2/D)\sum_{j<i}\tau/s_j^2 \le 1/(D s_i^2)\). We used \(\sum_{j<i}\tau e^{2j\tau}\le (s_i^{-2}-1)/2\). Also \(d_{i+1}\ge .9d_i\).

In a **good** state every live degree is within \((1\pm e_i)d_i\); stop and declare failure at the first bad state. Independently mark edges at rate \(\rho_i\), select isolated marked edges, and delete all vertices incident to *any* marked edge. Independently of marks, toss at each vertex \(v\) one thinning coin with retention \(\kappa_v=\gamma/(1-\rho_i)^{\deg(v)}\le1\); also delete vertices failing these coins. Matched vertices remain credited even if their extra coin failed. Thus in a good state the probability a given live vertex survives the round is **exactly** \(\gamma\).

**Degree martingale (why the errors do not drift).** Fix \(v\) and consider an auxiliary process in which its incident marks are forced absent and its coin is forced retained, until the first bad state. For one round this is exactly conditioning \(v\) to survive given the whole current history. For each edge \(vuw\), the remaining trials incident at \(u,w\) cover exactly \(\deg(u)+\deg(w)-2\) distinct edges by linearity. Including their two independent survival coins, its conditional retention probability is exactly \(\gamma^2/(1-\rho_i)^2\). Hence in this auxiliary process \(Y_i=\deg_i(v)/d_i\), stopped at the first bad state, is a martingale with \(Y_0=1\). The ordinary probability of \(v\) surviving until and first witnessing failure at index \(i\) is at most the auxiliary probability: good transition probabilities along paths where \(v\) survives differ by the deterministic factor \(\gamma\) per step. We do not condition on future goodness.

**Concentration after multiple rounds.** Given a good history in the auxiliary process, the raw next degree depends on at most \(3d_i^2\) outside edge trials, each with flip effect \(\le3\) (the pairs of neighbors of \(v\) are disjoint), and on at most \(2.2d_i\) neighbor thinning coins, each with effect 1. Mark probability \(\rho_i\le\tau/d_i\), and coin-failure probability is at most \(2e_i\tau\), since \(\kappa_u=\exp[-\tau(1-\deg(u)/((1+e_i)d_i))]\). Thus raw variance proxy \(\le 30\tau d_i\). For the centered normalized increment, the bound proved in §3 before optimizing \(\lambda\) gives exponential moment at most \(\exp(40\lambda^2\tau/d_i)\) for \(|\lambda|\le d_i/4\). This also bounds the zero increments after an early stop. Iterating conditional moment bounds to an arbitrary horizon \(i\), use
\[
    V_i\le 40/(D s_i^2),\qquad B_i\le 4/(D s_i^2).
\]
Markov with both signs as in §3 yields
\[
 \Pr(|Y_i-1|>e_i)\le2\exp\{-\min(e_i^2 D s_i^2/160,\ e_i D s_i^2/8)\}
    \le 2e^{-100L},
\]
since \(D s_i^2\ge2^{32}L\). If an ordinary process first fails, some live vertex at that time has this violation; union over \(50q^2\) vertices and \(T\le q\) times gives probability \(<q^{-20}\). This argument controls the whole normalized martingale; summing single-round absolute errors instead does not yield the asserted loss.

**Waste and restriction to one copy.** In any good round the chance a protected vertex is incident to a mark but not to an isolated mark is \(\le4\tau^2\), by summing over an incident edge and another incident to one of its vertices. A thinning failure has probability \(\le2e_i\tau\). One live protected row of a good process has survival probability up to step \(i\) at most \(s_i\); on a first bad history pessimistically charge all rows. Its final missed probability is at most
\[
 s_T+\sum_{i<T}s_i(4\tau^2+2e_i\tau)+q^{-20}
  \le 2^{20}\,L^{3/2}/\sqrt{k}.
\]
Indeed \(\sum s_i\tau\le2\), \(e_i s_i=1000\sqrt{L/D}\), \(\tau T\le L\), and \(s_T\le2^{17}\sqrt{L/D}\). Taking expectation over at most \(k\) rows yields the lemma. Every selected edge at a protected row uses its own original copy, so this is a rainbow packing of actual cells. Equal counts of missed rows/columns follow from equal initial part sizes.

## 5. Fit the two estimates

Since \(k/q>.999,\ \eta=2^{-14}\) and \(\beta=t/(2^8q)\), condition (3) allows at least \(2^{-38}t\) missing pairs. The bound \(2^{20}\sqrt k L^{3/2}\) of §4 is smaller than this for the range of Theorem N. Apply all the handles to the union of the reserve and the main matching, obtaining a complete rainbow matching. Neither the shape of \(X\) nor whether \(2\parallel q\) or \(4\mid q\) enters the conclusion. No absorption, hypergraph packing, or Hall–Paige theorem has been used without proof.

**Scope of the improvement.** Fourier slack alone would not have yielded this exponent: the old one-edge greedy handles could not repair a positive multiple of \(t\). Conversely the new method still needs an expected \(\asymp\eta\beta^2k\) choices of the second edge for a *specified* intermediate row and final column. This is \(O(t^2/q)\); for fixed \(t\) it vanishes. The resulting integer quota at **every** intermediate pair cannot follow from the sampling argument (the expected number at any given pair is \(o(1)\)). This is a limitation of the construction, not an obstruction to the original matching. Some intermediate rows could in principle be abandoned instead of forced to work at every anchor.

## 6. Small holes: the exact sum condition and explicit switches

Use additive coordinates \(C_q\) temporarily. Write \(R,C,Z\) for omitted rows, columns and output colors of a size-\(q-t\) transversal; \(h=q/2\). Then
\[
                      \sum Z=h+\sum R+\sum C\pmod q.                       \tag{6}
\]
Proof: the sum of all elements is \(h\). Sum the used colors in the two ways \(h-\sum Z=(h-\sum R)+(h-\sum C)\), and \(-h=h\). Thus in multiplicative field coordinates \(\prod Z=-(\prod R)(\prod C)\). In particular for \(t=0\) the whole table genuinely fails. For \(1\le t<q\), the required residue for the sum can always be obtained by some \(t\) distinct colors. Start at \((0,1,\dots,t-1)\), increment the rightmost entry to \(q-1\), then the next to \(q-2\), etc. Every consecutive integer sum up to \(t(2q-t-1)/2\) is traversed. The width \(t(q-t)\ge q-1\) covers every residue. This is necessary arithmetic only, not simultaneous matching.

### 6.1 Two holes in all even orders: one explicit circulant slice

If one pair of omitted rows is antipodal and the difference of the two omitted columns generates \(C_q\), translate the row holes to \(0,h\) and the column holes to \(0,d\), with \(d\) a unit. For \(1\le j<h\), assign row \(jd\) column \((j+1)d\); for \(h<j<2h\) assign row \(jd\) its own column. The first group gives odd outputs \((2j+1)d\), the second even outputs \(2jd\), distinct within each group. Columns are precisely the required \(q-2\). Translation and symmetry permit interchanging the two sides. This includes \(2\parallel q\) and \(4\mid q\).

### 6.2 A lift that includes the carry, rather than treating \(C_{2h}\) as a direct product

For \(4\mid q\) put \(q=2h\), \(h\) even. Use representatives \(0,\dots,h-1\). In a projected triple \((u,v,z=u+v\bmod h)\) the high bits satisfy
\[
            \epsilon_u+\epsilon_v+\epsilon_z=\lfloor(u+v)/h\rfloor\pmod2.
\]
The carry is real (e.g. \(u=v=h-1\)), so an application of the split odd-\(h\) formula without it is not a proof. At each double resource the two bits have opposite parity. At a singleton row/column the bit is prescribed by the surviving lift, while a singleton output leaves its bit free. One variable per triangle-resource incidence gives exactly this system. In a component with any free output it is solvable: fix non-tree edges arbitrarily and successively solve the tree toward that free vertex; additional free vertices may have arbitrary parity. Thus the actual carry need not vanish or be artificially canceled in such a component. This applies to fixed, not merely selectable, high bits of the holes.

For two deletions take two layers on \(C_h\)
\[
         (u,su+b_j,(1+s)u+b_j),\quad j=0,1
\]
where \(s\) is a unit, \(\gcd(1+s,h)=2\), and \(b_0-b_1\) is a unit. Rows and columns each occur twice; each output has two occurrences in the **same** layer, whose \(u\)'s differ by \(h/2\); the parity of the output selects the layer. The shared-row and shared-column edges on the \(2h\) triangles make one cycle because the step \((b_0-b_1)/s\) generates \(C_h\). Output edges add its antipodal matching: \(h/2\) steps in the base shift equal displacement \(h/2\) since the step is odd. Deleting any two triangles leaves the graph connected for \(h\ge4\). To see this, number vertices of the cycle mod \(2h\) and put the deletions at 0 and \(j\le h\). If \(j>1\), vertex 1 of the short arc and its opposite \(h+1\) join the two remaining arcs; for \(j=1\) there is only one arc. If the two deleted projected outputs are distinct, each is now a free singleton, so the lift to \(C_{2h}\) succeeds.

**A general mixed-parity criterion.** Write \(d_R,d_C\) for the two differences of row and column holes (signed arbitrarily). If their parities are different and \(\gcd(d_R,d_C,h)=1\), a matching exists. Choose a pairing and a slope \(s\) so \(d_C-sd_R\) is a unit mod \(h\). At the prime 2 choose \(s=1\bmod4\) if \(4\mid h\), otherwise odd suffices; the difference is already odd. At primes \(\ell\ge5\) exclude \(0,-1\) and at most one further slope, using the joint gcd condition. If \(3\mid h\) take \(s=1\bmod3\); if needed reverse the column pairing, since \(d_C\) and \(-d_C\) cannot both equal \(d_R\bmod3\) unless both vanish. Lift by CRT. The resulting two intercepts differ by the required unit. The sums at the punctures differ by parity, so §6.2 applies.

**Further dyadic slices.** Write \(q=2^a,\ a\ge3,\ x=v_2(d_R),y=v_2(d_C)\) using full nonzero differences, \(x,y\le a-1\). There is a two-hole matching in each of the following cases:
1. \(\min(x,y)=0\).
2. \(x=y<a-2\).
3. \(|x-y|=1\).

Here are the details that matter at repeated projections. If precisely one difference is odd, the mixed-parity result applies. If both are odd, use instead projected layers \((2u+b,-u,u+b)\): rows are split by parity, columns and outputs are units, and the same cycle-plus-antipodes proof holds with these resources permuted. For any pairing the intercept difference is odd. Choose the pairing so the *actual outputs* at the deleted triangles are distinct modulo \(h\). Both pairings could fail only if \(2d_R=2d_C=0\bmod h\); this is impossible for odd differences and even \(h\ge4\). The component again has a singleton output (outputs each occurred twice).

For case 2, put both punctures in one layer. Choose an orientation and an odd \(s\equiv1\bmod4\) such that \(s d_R=d_C\bmod h\). This follows by dividing out \(2^x\) and negating one oriented odd quotient if necessary; the remaining modulus is divisible by 4. The other layer has intercept increment 1. Because \(v_2(1+s)=1\), the two output projections differ modulo \(h\) as \(x+1<a-1\). For case 3 transpose if necessary so \(y=x+1\). Use layers \((u,su+b,(1+s)u+b)\) with \(\gcd(s,h)=2\), choosing \(s d_R=d_C\bmod h\): divide by \(2^x\) and solve for a slope of valuation 1 (also when the right side becomes 0 modulo the residual 2). The split coordinate is now the column; row and output are permutations in each layer. The shared row/output cycle has generator \((b_0-b_1)/(1+s)\) and the split-column edges are antipodal. Put the punctures in one layer, the other intercept increment 1; \(1+s\) odd and \(d_R\ne0\bmod h\), so the deleted outputs are distinct. This proof does not require the column holes to have distinct projections.

### 6.3 Characterization of the canonical one-row switching orbit (and a real obstruction)

Normalize one missing row and one missing column by independent multiplicative translations to 1. Fix the two column holes \(1,b,\ b\ne0,1\); the second target row hole \(a\) is arbitrary in \(G\setminus\{1\}\). Start with the one-hole scaffold \(f(u)=1/(1-u)\), delete the entry in column \(b\). We allow one-row switches that leave the fixed missing row 1 and both missing columns untouched: fill the other missing row with a free color, displace the current occupant of that column. These are real switches on the current matching, not merely formal manipulations on original cells.

Put \(T_b(z)=-1-b/z\) on \(\mathbf P^1(\mathbf F_p)\), \(T_b(0)=\infty,\ T_b(\infty)=-1\), and \(m_b=|\operatorname{Orb}_{T_b}(\infty)|\). Then the complete set of reachable other row holes for this starting matching and this switching rule is
\[
 \bigl\{\,1+z/b: z=-1,T_b(-1),\ldots,\ z\text{ strictly before }-b\,\bigr\},
       \qquad \#=m_b-3 .                                                   \tag{7}
\]
In particular if \(m_b=p+1\) **every** prescribed second row works. This criterion depends on the order of a fractional linear transformation, not on the cyclic order of \(G\).

Proof. For consecutive \(z,z'=T_b(z)\), the uncovered row is \(w=1+z/b\) and the two free colors are \(z,z'\), with \(zz'=-bw\). At \(z=-1\) this is the deleted row \(1-1/b\) and the colors \(-1,b-1\). To advance, give \(w\) color \(z\) using column \(c=-b/z'\). Before \(z'=-b\) these columns are all fresh (different \(z'\)'s) and not 1 or \(b\), so their old occupant still equals \(1-1/c\). Removing it frees exactly row \(1+z'/b\) and old color \(c-1=T_b(z')\), proving the induction by actual switches. The sequence ends \(-b,0,\infty\), so (7) omits exactly these three points and the count follows. The initial and final states admit only one direction or none: the alternative initial color leads to missing column \(b\); the putative forward step at the last valid state would use missing column 1. In intermediate states there are at most two choices (only two colors are free), and the preceding switch can be undone. Consequently the path exhausts the connected component under this fixed switching rule. It is **not** the set of all rainbow matchings of the punctured board.

Two checks guard against overinterpreting (7):
* At \(b=1/2\bmod p\), the projective orbit is \(\infty,-1,-1/2,0\); the starting solution has exactly one possible second row (\(-1\)) and cannot move at all by this operation. A uniform bounded-switch shortcut from this scaffold is therefore false **even before bounding the length**.
* For the legal two-hole intervals the missing rows, up to scalar, are \(\{1,-1\}\) or \(\{1,2\}\) (also reflected endpoint if allowed). By transposing, use \(b=-1\) or \(b=2\) in (7) for arbitrary column ratios. These two *fixed* transformations always cover a growing family, without assuming a primitive-element conjecture. In the matrix \(\left(\begin{smallmatrix}-1&-b\\1&0\end{smallmatrix}\right)\), the lower left entry of the \(j\)-th power is the integer \(u_j\), \(u_0=0,u_1=1,u_{j+2}=-u_{j+1}-b u_j\). It satisfies \(|u_j|\le3^{j-1}\) for \(j\ge1\) and never vanishes over \(\mathbb Q\): for \(b=-1\) the magnitudes are Fibonacci numbers; for \(b=2\) the eigenvalue ratio has trace with its inverse \(1/2-2=-3/2\), not an integer and so not a rational algebraic integer as it would be for a root of unity. At \(j=m_b\) the lower left entry vanishes modulo \(p\); hence \(m_b\ge1+\log_3 p\). This is only a logarithmic number of guaranteed column ratios, not every column pair.

