# 近满横截线：任意有限阿贝尔群的精确修正版

**已证。** 令 \(G\) 为任意有限阿贝尔群，\(n=|G|\ge K:=2^{125000}\)，\(1\le t\le n^{1/2+1/950}\)，\(k=n-t\)。对任意两个 \(k\) 元集 \(E_1,E_2\)，存在彩虹完美匹配，当且仅当存在一个 \(t\) 元集 \(Z\) 满足
\[
          \sum_{z\in Z}z=s_G-s_{E_1}-s_{E_2},\qquad s_E:=\sum_{x\in E}x.
\tag{A}
\]
这个条件自动成立，唯一例外是：\(G\) 为指数 2 的群、\(t=2\)，且 (A) 的右侧为 0。该例外确实不可能，例如任意大 \(C_2^d\) 中取两侧缺同一对点，便要求两个不同的缺色和为 0。原始无条件推广在此有反例。

以下完整论证继承第四轮的整体 Fourier 框架，但低频估计改用**两套分拆的全幺模子式**，不依赖循环群或有理数秩在复合模数中保留。没有引用外部双射计数、Hall–Paige、MP、KKKO 或吸收定理。

## 1. 校准和有限阿贝尔 Fourier

令 \(\gamma=1/380,\ \delta=1/950,\ L=\ln k,\ M=\lfloor k^\gamma\rfloor,\ J=\lfloor k/L^4\rfloor\)。由 \(\ln2>.69\)、\(k\ge n/2\) 得 \(L\ge L_0:=86000\)，亦有 \(\ln n\le2L,\ t\le2k^{1/2+\delta}\)。使用以下数值校准：
\[
 e^{L/3800}\ge4800L,\qquad e^{L/380}\ge L^6,\qquad
 e^{L/3}\ge L^6,\qquad M<J< k/2 .
\tag{1}
\]
前三个只需在 \(L=L_0\) 验证：\(4800L_0<2^{29}\) 且 \(L_0/3800>29\cdot.7\)，\(L_0<2^{17}\) 且 \(L_0/380>102\cdot.7\)。相应的 \(e^{L/a}/L^b\) 在 \(L>ab\) 时递增；第三式比第二式更宽裕。再由 \(e^{(1-\gamma)L}\ge L^6\) 得 \(k/L^4\ge e^{\gamma L}L^2\)，故取整后仍有 \(M<J\)。

有限阿贝尔群的特征可如下自包含获得。若特征已定义在子群 \(H\) 上，将其扩张到 \(H+\langle x\rangle\)：设商中 \(x+H\) 的阶为 \(a\)，给 \(\chi(x)\) 任选 \(a\) 个复数单位根中的一个，使 \(\chi(x)^a=\chi(ax)\)。通过 \(\chi(h+jx)=\chi(h)\chi(x)^j\) 得恰好 \(a\) 种扩张，定义因等式 \(\chi(x)^a=\chi(ax)\) 与表示选择无关。迭代得到 \(n\) 个特征；任意非零点可由其循环子群的特征再扩张而分离。在群上求和，非平凡特征的和因平移等于其非平凡倍数而为零；在对偶群上求和同理。这里写 \(\chi=0\) 表示平凡特征。任意 \(s_G\) 均照 (A) 使用：反元素配对后，它是所有自身为反元素的点之和；该集合是 \(\mathbb F_2\)-向量空间，故和只在恰有一个非零二阶元素时等于该元素，其余为零。

## 2. 选定平衡、低偏差的缺色

必要性由匹配全部颜色求和立即得到 (A)。充分性先选取 \(Z\)，使其满足 (A) 且
\[
      \tau:=\max_{\chi\ne0}\left|\sum_{z\in Z}\chi(z)\right|
      \le16\sqrt{t\ln n}\le n^{1/4+\delta}.
\tag{2}
\]
若 \(t=1\) 直接选一元素。若 \(2G\ne\{0\}\) 且 \(t\ge2\)，先抽取 \(t-2\) 个点；若 \(2G=\{0\}\) 且 \(t\ge3\)，先抽取 \(t-3\) 个点。记抽取的数为 \(\ell\)。同第四轮的简短集中论证：无放回依次取点，对非平凡 \(\chi\) 的实部、虚部，总抽样和的条件期望第 \(i\) 步依赖新点的系数为 \((n-\ell)/(n-i)\le1\)，故中心化增量至多 2。由 \(e^u\le1+u+u^2\) 对 \(|u|\le1\)，对 \(|\lambda|\le1/2\) 条件矩母函数至多 \(e^{4\lambda^2}\)。若 \(\ell\ge4\ln n\)，取 \(\lambda=\sqrt{\ln n/\ell}\) 得每个实部、虚部偏差超过 \(8\sqrt{\ell\ln n}\) 的概率 \(\le2n^{-4}\)；否则由点值有界直接满足。并集界确保固定一个低偏差样本 \(Q\)。

在 \(2G\ne\{0\}\) 时，把剩余规定和记作 \(d\)，求 \(x,d-x\) 不同且不在 \(Q\)。禁值至多 \(2|Q|+|\ker 2|\le2t+n/2<n\)，因为 \(t\le n^{1/2+\delta}\) 给 \(t<n/4\)。在指数 2 情形 \(t\ge3\)，选 \(x\notin Q\cup\{d\}\)，再选 \(y\) 避开 \(Q\cup\{x,d\}\) 和使 \(z=d-x-y\in Q\) 的值，总共不超过 \(2|Q|+2\) 个禁值；所得 \(z\) 与 \(x,y\) 均不同。最后指数 2 且 \(t=2,d\ne0\) 时直接取 \(\{0,d\}\)。加至多三个点，(2) 第一界由 \(8\sqrt{2\ell\ln n}+3\le16\sqrt{t\ln n}\)。第二界由 \(t\le n^{1/2+\delta}\) 和 \(e^{u/1900}\ge16\sqrt u\) 在 \(u=\ln n\ge86000\) 成立：在下端用 \(u_0<2^{17}\)，再比较指数比值递增。取 \(E_3=G\setminus Z\)。

下文用第四轮保留的编号 (3)–(16) 以便对照。

## 3. Set up the Fourier sum

For a \(k\)-set \(E\), let \(\pi\) be a uniform random bijection \([k]\to E\), and define
\[
 F_E(\boldsymbol\chi)=\mathbb E_\pi\prod_{j=1}^k\chi_j(\pi(j)).
\]
Let \(F_i=F_{E_i}\). Define the normalized main sum and the probability separately:
\[
 S=\frac1n\sum_{\boldsymbol\chi}F_1(\boldsymbol\chi)F_2(\boldsymbol\chi)\overline{F_3(\boldsymbol\chi)},\qquad
 \Pr(\pi_1+\pi_2=\pi_3\ {\rm coordinatewise})=n^{1-k} S.
\tag{3}
\]
This is the character identity for the delta function at zero in each coordinate, namely a finite geometric series. The summand is invariant under a common shift of all \(k\) characters by any character, by the balance \(s_{E_1}+s_{E_2}-s_{E_3}=0\). Let the *defect* of a frequency vector be \(m=k-\max_\chi|\{j:\chi_j=\chi\}|\). If \(m\le J\) it has a unique majority character, which by shift can be made trivial with an exact multiplicity factor \(n\). In \(S\), defects \(m\le J\) therefore contribute the ordinary sums over vectors supported on exactly \(m\) nontrivial coordinates. We estimate three ranges: \(m>J\), \(M<m\le J\), and \(m\le M\).

## 4. High defect: entropy and elementary coefficient extraction

Consider \(s\) distinct characters \(\chi_i\) of multiplicities \(a_i\) and define \(Q=k!/\prod_i a_i!\), \(H=\sum_i a_i\ln(k/a_i)\). The coefficient of \(\prod_i z_i^{a_i}\) in \(\prod_{x\in E}(\sum_i\chi_i(x)z_i)\), divided by \(Q\), is \(F_E\). Extract the coefficient by averaging over phases of modulus \(|z_i|=\sqrt{a_i/k}\) (uniform roots of unity of order \(>k\) suffice). The geometric mean of the product of \(k\) absolute values is at most the quadratic mean by AM–GM. The sum of the squares over \(E\) is at most their sum over the full group, which is \(n\sum_i|z_i|^2=n\) by orthogonality. Dividing by \(\prod|z_i|^{a_i}\) gives
\[
 |F_E|\le Q^{-1}(n/k)^{k/2}e^{H/2}
       \le Q^{-1/2}\exp\left(t/2+\tfrac{s}{2}(1+\ln(k/s))\right).
\tag{4}
\]
The second inequality follows by comparing \(\ln(a!)\) to \(\int_1^a\ln x\,dx\), with discrepancy in \([0,\ln a]\); hence \(H-\ln Q\le s-1+\sum_i\ln a_i\le s(1+\ln(k/s))\). Also \(k\ln(n/k)\le t\).

There are at most \(\binom ns\binom{k-1}{s-1}\) choices of characters and their ordered positive multiplicities, and \(Q\) vectors for each choice. The entropy penalty on bounding the absolute triple sum for a fixed \(s\), in addition to the factor \(Q^{-1/2}\), is at most \(\exp(1.5t+4s(1+\ln(n/s)))\), using \(\binom ns\le(en/s)^s\) and the same bound for \(\binom{k-1}{s-1}\le\binom{k}{s}\). We have both \(\ln Q\ge m/8\) and, for \(s\ge2\), \(\ln Q\ge sL/3\). For the first, if \(m\le k/2\) use \(Q\ge\binom{k}{m}\ge(k/m)^m\). Otherwise accumulate multiplicities until the first time the sum is at least \(k/4\); the sum is below \(3k/4\), so use the corresponding binomial and its smaller argument \(\ge k/4\). The binomial lower bound follows by writing the product \(\prod_{i=0}^{j-1}(k-i)/(j-i)\). For the second, \(\prod_i a_i!\le (k-s+1)!\): moving one unit from any nonlargest multiplicity \(>1\) to a largest multiplicity does not decrease the product. The logarithm of \(k!/(k-s+1)!\) is at least \((s-1)(L-1)\), since the average of the top \(s-1\) terms in \(\ln1,\ldots,\ln k\) exceeds the full average, itself at least \(L-1\).

If \(m>J\), then \(m>k/L^4\). For \(s\le m/L\), the monotonicity of \(s(1+\ln(n/s))\) gives
\[
           4s(1+\ln(n/s))\le \frac{4m}{L}(2+5\ln L)\le m/128.
\]
For \(s>m/L\) use \(4s(2+5\ln L)\le sL/24\le(\ln Q)/8\). Also \(1.5t\le m/128\) by \(t/m\le2L^4 e^{-(1/2-\delta)L}\le2/L^2\). In both cases the penalty is bounded by \(\exp((\ln Q)/4)\). This comparison applies to each eligible multiplicity profile and hence to the worst one for each \(s\). Thus the full high-defect absolute sum, even omitting division by \(n\), is at most
\[
                    k e^{-k/(32L^4)}<1/100.
\tag{5}
\]
The displayed numerical inequalities hold for \(L\ge86000\) (use (1) and note that \((2+5\ln L)/L\) is decreasing); for the last one, \(e^L\ge L^8/8!\) suffices.

## 5. Two sparse estimates

Write \((k)_m=k(k-1)\cdots(k-m+1)\). When only \(m\) arguments are nontrivial, \(F_E\) is the expectation over ordered distinct samples of length \(m\) in \(E\), and we suppress the trivial arguments.

**Pointwise bound.** For \(0\le\eta\le1/4\), suppose each nontrivial character of order 2 occurs at most \((1-\eta)m+3\) times. Then for \(1\le m\le J\),
\[
 |F_E|\le B_0\exp\left(9\ln m+4t\sqrt{m/k}+2m^{3/2}/\sqrt k\right)
                    (1-\eta)^{m/2}\binom{k}{m}^{-1/2},
 \qquad B_0=1+2t/\sqrt k .
\tag{6}
\]
To see this, expose the final sample. Summing its character over \(E\) contributes \(S_E(\chi_m)F_E(\chi_{<m})\), with \(|S_E(\chi_m)|\le t\) because the full group sum is zero. Subtract the \(m-1\) forbidden sample values, by merging \(\chi_m\) with the corresponding character (divide all these terms by \(k-m+1\)). A merge to the trivial character removes both nontrivial arguments. If an order-2 character occurs, choose one of the most frequent among them as the final one; it cannot appear anew in a merge with another nontrivial character, and there are at most \((1-\eta)m+2\) merges to the trivial character. Each other order-2 character occurs at most \(m/2\) times before the merge, hence at most \(m/2+1\le(1-\eta)(m-2)+3\) after any merge. If none occurs, choose a character of largest multiplicity; its distinct inverse occurs at most \(m/2\) times and a single merge can only create one order-2 character. In both cases every resulting vector remains in the stated class at its smaller support. Therefore the maxima \(U_m\) within the class obey
\[
 U_m\le ((t+m)U_{m-1}+((1-\eta)m+2)U_{m-2})/(k-m+1)\quad(m\ge2).
\]
Set \(g_m=(1-\eta)^{m/2}\binom{k}{m}^{-1/2}\). After dividing by \(g_m\), the first coefficient is at most \(2(t/\sqrt{km}+\sqrt{m/k})\); the second is at most \((1+3/m)(1+1/m)(1+1/k)\le1+9/m\). These follow directly from the ratios of consecutive binomial coefficients, using \(m\le k/2\) and \(\sqrt{m/(m-1)}\le1+1/m\) for \(m\ge2\). Bases are \(U_0=1\), \(U_1\le t/k\). Bound the recurrence by its running maximum times the sum of the coefficients, then use \(1+y\le e^y\), \(\sum_{j=2}^m1/j\le\ln m\), \(\sum_{j=2}^m j^{-1/2}\le2\sqrt m\), and \(\sum_{j=2}^m \sqrt j\le m^{3/2}\). This proves (6).

**Sparse Parseval.** The sum of \(|F_E|^2\) over all frequency vectors with exactly \(m\) nontrivial arguments is at most
\[
 2\binom{k}{m}^{1/2}
                 \exp\left(2t\sqrt{m/k}+6m^{3/2}/\sqrt k\right)
 \qquad(1\le m\le J).
\tag{7}
\]
Fix the positions of the \(m\) arguments. By inclusion–exclusion and orthogonality, the squared sum over nontrivial characters in these positions is
\[
 \sum_{j=0}^m(-1)^{m-j}\binom mj\,\frac{n^j}{(k)_j}
       =\frac1{k!}\int_0^\infty e^{-y}y^{k-m}(n-y)^m\,dy .
\]
Indeed when unrestricted characters are summed on \(j\) positions, two independent bijections agree on the tuple on these positions with probability \(1/(k)_j\). The equality on the right is the binomial theorem and \(\int_0^\infty e^{-y}y^d\,dy=d!\), obtained by integration by parts. Bound the integral's absolute value by \((k-m)!/k!\cdot\mathbb E|n-Y|^m\) where \(Y\) has density \(e^{-y}y^{H_0-1}/(H_0-1)!\), \(H_0=k-m+1\). Direct integration gives the moment generating function \(\mathbb E e^{\lambda(Y-H_0)}=e^{-\lambda H_0}(1-\lambda)^{-H_0}\). For \(|\lambda|\le1/2\) its logarithm is at most \(H_0\lambda^2/2+2H_0|\lambda|^3\) by the logarithm series. Use \(\lambda=\sqrt{m/H_0}\le1/2\) and \(|w|^m\le(m/(e\lambda))^m e^{\lambda|w|}\), the latter by maximizing \(x^m e^{-\lambda x}\). Since \(e^{\lambda|w|}\le e^{\lambda w}+e^{-\lambda w}\) and \(|n-H_0|\le t+m\), this gives
\[
 \mathbb E|n-Y|^m\le 2(mH_0/e)^{m/2}
       \exp\left((t+m)\sqrt{m/H_0}+2m^{3/2}/\sqrt{H_0}\right).
\]
Now use \(H_0\in[k/2,k]\), \((k-m)!/k!\le k^{-m}e^{m^2/k}\) by \(-\ln(1-u)\le2u\) for \(u\le1/2\), and \((m/(ek))^{m/2}\le\binom{k}{m}^{-1/2}\). Multiply by \(\binom{k}{m}\) choices of positions to obtain (7).

## 6. Intermediate defect

For \(M<m\le J\), choose \(\eta=\ln(k/m)/(100L)\). If every order-2 character occurs at most \((1-\eta)m\) times, use (6) on one factor and (7) with Cauchy–Schwarz on the other two. The absolute sum over these vectors is at most
\[
  2 B_0\exp\left(9\ln m+6t\sqrt{m/k}+8m^{3/2}/\sqrt k-\eta m/2\right).
\tag{8}
\]
Otherwise the vector is among at most \(\binom{k}{m}2^m n^{\eta m+1}\) possibilities, with \(n\) choices an upper bound for the exceptional repeated order-2 character. Use (6) with \(\eta=0\) on each factor and \(\binom{k}{m}\ge(k/m)^m\); the logarithm of the resulting bound is at most
\[
 \ln n+3\ln B_0+27\ln m+12t\sqrt{m/k}+6m^{3/2}/\sqrt k
          +m\ln2+\eta m\ln n-\tfrac{m}{2}\ln(k/m).
\tag{9}
\]
For clarity, the explicit estimates here are \(m>k^\gamma\ge L^6\), \(t/\sqrt{km}\le2e^{-(\gamma/2-\delta)L}=2e^{-L/3800}\le1/(2400L)\), \(\ln B_0\le L\), \(\sqrt{m/k}\le L^{-2}\), and \(\eta\ge\ln L/(25L)\). In (8) the log except \(\ln2-\eta m/2\), divided by \(m\), is at most \(10/L^5+1/(400L)+8/L^2<1/(100L)\). In (9), \(\eta\ln n\le (1/50)\ln(k/m)\), while the other positive terms divided by \(m\) are at most \(32/L^5+1/(200L)+6/L^2+\ln2<1\). Since \(\ln(k/m)\ge4\ln L\), (8) is at most \(2e^{-m/(100L)}\) and (9) is at most \(-m\). Summing over at most \(k\) choices of \(m\) bounds the intermediate absolute sum by \(2k e^{-L^5/100}+k e^{-L^6}<1/100\).

## 7. Major arcs: the partition count

For \(m\le M\) fix the \(m\) nontrivial positions. For any \(E\) the exact expansion is
\[
 F_E=(k)_m^{-1}\sum_{\mathcal P}(-1)^{m-|\mathcal P|}
                 \prod_{B\in\mathcal P}\left((|B|-1)!\,
                    \sum_{x\in E}\prod_{j\in B}\chi_j(x)\right),
\tag{10}
\]
To prove (10), start with a tuple of arbitrary samples and multiply by the indicator that they are distinct. A partition whose blocks impose equality of the corresponding samples is weighted by the signed count of permutations having exactly those blocks as their cycles. For a tuple with a repeated value the weight summed over all such permutations is zero: within any equality class of size \(\ge2\), multiply by a fixed transposition to pair opposite signs. For a distinct tuple only the identity remains.

Split the block sum for \(E_i\) into \(n\,1_{\sum_{j\in B}\chi_j=0}\) (a *good* block) and minus the Fourier coefficient of \(G\setminus E_i\) (a *bad* block). A good singleton vanishes on the nontrivial positions. The same expansions with complex conjugates apply to the third factor. We call a pair *common* if it is the same good two-element block in each of the three partitions. Let there be \(j\) such pairs and \(r=m-2j\) remaining coordinates, with no common pair on those coordinates. On a common pair the character assignments have exactly \(n-1\) choices, and its signed weight in the three expansions is \(-n^3\). It is isolated from the rest of the diagram.

When \(r=0\), straightforward counting of choices of positions and pairings gives the contribution to \(S\) at \(m=2j\) as
\[
       \frac{(-1)^j}{2^j j!}\,W_m,\qquad
       W_m=\frac{n^{2m}(1-1/n)^j}{(k)_m^2}.
\tag{11}
\]
For \(m\le M\), \(0\le\ln(n^{2m}/(k)_m^2)\le 4m(t+m)/n\) by \(-\ln(1-u)\le2u\). Here \(m\le n^\gamma\), \(t\le n^{1/2+\delta}\), and all terms \(4n^{\gamma-1/2+\delta}\), \(4n^{2\gamma-1}\), and \(m/n\) are at most \(4(\ln n)^{-6}\) by (1), since their exponential decay rates in \(\ln n\) exceed \(1/3\). In particular \(|W_m-1|<1/1000\) and \(n^{2m}/(k)_m^2<2\). The truncated alternating sum of \(1/(2^j j!)\) is at least \(1/2\) for any truncation ending at \(j\ge0\): the first two terms are \(1, -1/2\), and all remaining consecutive even/odd pairs are nonnegative. Thus (11) contributes at least \(1/2-2/1000\).
## 8. 主弧非共有对图：用两套分拆替代三套秩

固定一个有 \(r\ge1\) 剩余位置的标记分拆图。第三因子的复共轭不影响绝对值，且好块的方程都是块内特征和为零。设因子 \(i\) 里有 \(g_i\) 个好块、\(b_i\) 个坏块，定义
\[
  D_i=r/2-g_i,\quad D=\sum_iD_i,\quad b=\sum_i b_i,\quad
  \sigma_i=r-2g_i-b_i\ge0 .
\]
设 \(b_{31}\) 是第三因子的坏单块数。好块至少两个位置，且每个非单坏块比其一个位置的配额再占至少一个位置，故
\[
 b_{31}\ge b_3-\sigma_3=2D_3-2\sigma_3,\qquad b\le2D.
\tag{12}
\]
对 \(i=1,2\) 各自定义 \(\rho_i\) 为只用因子 \(i,3\) 中好块的 \(0,1\) 关联行的有理数秩。再从因子 \(i\) 的坏块选 \(d_i\) 行，独立于好块行的张成空间，并在该商空间张成此因子的所有坏块行。由于单份分拆的全部块不交，\(d_i\ge g_i+b_i-\rho_i\)。记 \(h_i=r/2-\rho_i\)，所以
\[
            d_i\ge h_i+D_i-\sigma_i,\qquad h_i\le \min(D_i,D_3).
\]

**纤维是全群的幂，不损失行列式因子。** 在任一上述秩计算中，保留的好块独立行和所选坏块独立行都来自两份分拆。把因子 3 的行乘以 \(-1\)，关联矩阵每列最多一个 \(+1\)、一个 \(-1\)。这种矩阵任何非零方子式都为 \(\pm1\)：对某列至多有一非零项的情形展开并归纳；如每列恰有一正一负，则所有行相加为零，方子式为零。故对 \(u\) 个独立行，存在行列式 \(\pm1\) 的 \(u\) 列；固定其他 \(r-u\) 个变量，用整数伴随矩阵唯一解出这 \(u\) 个变量。此论证在任意阿贝尔群上有效，不对 \(n\) 作素性要求。于是指定这些块的和至多有 \(n^{r-u}\) 个原像。

在 (10) 的残余和中，第三因子的坏单块在原始非平凡支持上取绝对值 \(\le\tau\)，其他坏块 \(\le t\)。先取这个界，然后对头两因子的坏块乘积使用 Cauchy–Schwarz。在因子 \(i\) 的平方和中，可放弃另一因子 \(3-i\) 的好块约束，并放开所有位置特征非平凡的限制。保留因子 \(i,3\) 的 \(\rho_i\) 个独立好块行以及 \(d_i\) 个独立坏块行。对选中的坏块和求 Parseval，每个贡献 \(\sum_{\chi}|\widehat{1_{\mathrm{holes}}}(\chi)|^2=nt\)。否则用平方粗界 \(t^2\)。纤维估计给出平方和界 \(n^{r-\rho_i}t^{2b_i-d_i}\)。因此含好块的 \(n^{g_1+g_2+g_3}\) 权重后，整个残余图的绝对值至多
\[
 n^{g_1+g_2+g_3+r-(\rho_1+\rho_2)/2}
                 t^{b-(d_1+d_2)/2-b_{31}}\tau^{b_{31}} .
\tag{13}
\]
这里 \(t\) 的幂非负，因为 \(d_i\le b_i\) 且 \(b_{31}\le b_3\)。除掉 \(n^{2r}\) 后代入 \(t\le n^{1/2+\delta}\) 与 (2)，所得指数至多 \(E_0+\delta b\)，其中
\[
 E_0=\tfrac12(h_1+h_2)-\tfrac12\sum_i\sigma_i
                         -\tfrac14(d_1+d_2+b_{31})
 \le\tfrac14(h_1+h_2-D_1-D_2-2D_3-\sigma_1-\sigma_2).
\tag{14}
\]
由于 \(h_1+h_2\le\min(D_1+D_2,2D_3)\)，此界 \(\le-D/6\)。

**没有共有好对的额外秩。** 在因子 \(i\)，每个大小至少 3 的好块须用 \(r-2g_i=2D_i\) 中的一单位，所以其好二元块至多漏 \(6D_i\) 个位置。在三者共有的至少 \(r-6D\) 个已配对位置上，因子 1 或 2 至少有一个与因子 3 配对不同，否则便是已删除的共有好二元块。对其中一个 \(i\)，它与因子 3 有至少 \(S=r/2-3D\) 个（在两者都有配对的位置）不同伙伴。若此下界为负仍然成立。把两套配对补为 \(r'=r+(r\bmod2)\) 顶点上的完美配对；并集由偶圈组成，公共边视为长 2 的平行圈。长度 \(v\) 的圈的无符号边行关联矩阵秩为 \(v-1\)：核中的顶点标号沿圈交替变号。至少 \(S\) 个点在长度 \(\ge4\) 的圈中，各长圈的贡献 \(\ge v/2+v/4\)。删掉补入的至多 \(3(D_i+D_3)+(r'-r)\) 条边，仍得
\[
 \rho_i\ge r/2+r/8-(15/4)D-(r'-r)/2 .
\]
另一个 \(h_{3-i}\le D_3\)。代回 (14)，丢掉非正 \(\sigma\) 项，有
\[
 E_0\le-r/32+(11/16)D +(r'-r)/8
                    \le-r/32+(37/48)D .
\tag{15}
\]
最后一步在 \(r\) 奇时用 \(D\ge3/2\)，偶时无需。合并两条直线界且用 (12) 的 \(b\le2D\)，得到 \(E_0+\delta b\le -r/180+\delta r/15\)：两界在 \(D=r/30\) 相交，加上 \(2\delta D\) 后一条递减、一条递增。

**求和。** 每份残余分拆的权重 \(\prod_B(|B|-1)!\) 的总和为 \(r!\)，且每块至多两种标记。选位置和删共有对给出的 \(1/r!\) 抵去一个阶乘，残余标记权重因此 \(\le 8^r(r!)^2\le n^{(2\gamma+1/40000)r}\)；这里 \(r\le M\le n^\gamma\)，且 \(8\le n^{1/40000}\)（在 \(\ln n\ge86000\)）。具体地，取 \(m\) 位置及 \(j\) 个共有对的选择数 \((k)_m/(r!2^j j!)\)，每对贡献绝对值 \(\le n^4\)，三个归一化分母为 \((k)_m^3\)。因 \(4j+2r=2m\)，剩余归一化因子只是 \(n^{2m}/(k)_m^2\le2\) 乘上述 \(1/r!\) 和 \(1/(2^j j!)\)。而
\[
     1/180-\delta/15-2\gamma-1/40000>1/6000.
\]
故总误差至多
\[
 2\sum_{j\ge0}\frac{1}{2^j j!}\sum_{r\ge1}n^{-r/6000}
                  \le8 n^{-1/6000}<1/100 .
\tag{16}
\]
由 (5)、(8)–(9)、(11)、(16)，\(S\) 大于 \(1/2-2/1000-3/100>0\)。有一个满足 \(\pi_1+\pi_2=\pi_3\) 的三双射，证毕。

## 9. 跨区间接口，以及更大洞数的有证切片

对 \(q=p-1\) 取循环指数，原题的 \(I\) 和 \(X\) 事实上只要是任意两个 \(k\)-集，就可用上面定理处理近满段。对 \(x=\ln q\ge86000\)，
\[
                e^{x/950}>2^{100}x^{3/2}.
\tag{17}
\]
在 \(x_0=86000<2^{17}\) 用 \(x_0/950>126\cdot.7\) 验证，然后 \(e^{x/950}/x^{3/2}\) 递增。这严格覆盖 Theorem N 的接口。中、高密度的接线见 [UNIFIED_DENSE_PRIME_PROOF.md](UNIFIED_DENSE_PRIME_PROOF.md)。

较大 \(t\) 有一个无区间的有证切片：若行、列洞均为同一个奇阶子群 \(H\) 的整陪集之并，对 \(G/H\) 先匹配留下的陪集，再在每对中用 \(a+h\leftrightarrow b+h\ (h\in H)\)。因为 \(h\mapsto2h\) 在 \(H\) 上为双射，不同陪集和内部都会保色互异。可以直接用商群在 (A) 下的定理，适用 \(t=|H|\,s\) 且 \(s\le |G/H|^{1/2+\delta}\)。若商是循环群且 \(s=1\)，甚至无需阈值：偶阶 \(2m\) 的代表 \(x=0,\ldots,2m-2\)，取 \(f(x)=x\)（\(x<m\)），或 \(f(x)=x+1\)（\(x\ge m\)），和依次走全体偶类与除 \(2m-1\) 外的奇类。左右独立平移可配任一单洞；奇阶用恒等和倍映射。

这不推广到任意大洞集。例：\(G=C_{4m}\)，两侧保留偶子群 \(H=2G\)，此时 \(k=n/2\)，所有候选颜色均在 \(H\)，若有完美彩虹匹配必须用完 \(H\)。但两侧元素和相加为 \(0\)，颜色和为 \(2m\ne0\)。所以对任意洞位置的统一定理不能越过这一密度而不附带条件。\(n^{1/2+\delta}<t<n/2\) 的一般非结构情况仍未闭合。本报告的完整定理不依赖 [有限检查](ROUND5_ABELIAN_CHECKS.py)。



### 小规模的附加明构造：指数 2 群，至多三洞

这部分不靠 Fourier，适用于 \(G=\mathbb F_2^d\)、\(k\ge1\)，且 \(t=1,2,3\)；\(t=2\) 仍要求 (A)。用以下简单线性模板：在任意 \(j\ge2\) 维空间，按有序基 \(e_1,\ldots,e_j\) 令 \(T e_i=e_{i+1}\ (i<j)\)，\(T e_j=e_1+e_2\)。其像为一组基；若 \(Tx=x\)，坐标给出 \(x_1=x_j,\ x_2=x_1+x_j=0,\ x_i=x_{i-1}\ (i\ge3)\)，故 \(x=0\)。因此 \(T\) 与 \(1+T\) 均可逆。若 \(T\) 把行洞映成列洞，删除这些边后 \((x,Tx)\) 立即给出彩虹匹配。行列可独立平移。

- 单洞平移成两侧同为 \(\{0\}\)，直接用模板；\(d=1\) 时只剩一格。
- 两洞各成 \(\{0,a\},\{0,b\}\)，(A) 恰要求 \(a\ne b\)。在 \(a,b\) 的二维空间用模板，且在维数至少 2 的补空间独立用模板；无补空间同样。若 \(d=3\)，直接以 \(a,b,c\) 为基用模板。
- 三洞各平移成 \(U\setminus\{0\},V\setminus\{0\}\)，其中 \(U,V\) 是二维平面：平移量取各三洞之和，得到三个和为 0 的不同非零点。若 \(U=V\)，在 \(U\) 用模板，补空间为 0 或至少二维时按上法。若环境仅三维，把洞写作两侧 \(\{1,2,3\}\)（整数记二进制向量），显式匹配 \((0,4),(4,5),(5,6),(6,0),(7,7)\)，其异或色为 \(4,1,3,6,0\)。
- 若 \(\dim(U\cap V)=1\)，取交线生成元 \(w\)，\(u,w\) 为 \(U\) 的基、\(w,v\) 为 \(V\) 的基，用次序 \(u,w,v\) 的基模板。补空间只有一维时把补基接在此序末尾，用四维模板。若 \(U\cap V=0\)，分别把 \(U\) 的基 \(u_i\) 与 \(V\) 的基 \(v_i\) 放入两组二维模板；补空间若仅一维，改用次序 \(u_1,v_1,u_2,v_2,c\) 的五维模板。两种情形的模板均把 \(U\) 映成 \(V\)。

这些构造并未声称对所有小的非初等 2 群或任意更多小洞都有匹配。脚本对小群平移轨道进行精确回溯，个别 \(k=n/2\) 实例即使总和可行也确不匹配；这不与大群定理冲突。
