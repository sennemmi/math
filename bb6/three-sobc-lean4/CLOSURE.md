# An inductive non-halting certificate for three six-state machines

**Mechanically checked in Lean 4.16.0; no external review or priority assumed.** The row numbers are 1-based
nonempty lines of the [515-machine BB(6) snapshot](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt).
The claims concern the exact transition tables, not priority, current
community status, or inclusion in any official database.

| Row | Machine | Normalized ABCDEF correspond to | Mirror | Entry |
|---:|---|---|---|---|
|59|1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD|ABCDEF|no|10 steps to Q(11)|
|73|1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---|FEABCD|yes|5 steps to Q(1)|
|348|1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---|FDEABC|yes|38 steps to Q(100)|

We work in the normalized table above. The three tables differ only at
the direction of the final halting operation after reflection/relabeling.
The proof never executes that operation. Throughout, subscripts of a word
are zero-based; leftmost bits are least significant when used as numbers.
Concatenation is implicit; powers are repetition; ε denotes the empty word.

## 1. Local kernel

For a word w let X(w) replace each b by b11, append 1, and pad by infinitely
many blanks on the right. A left stack L is padded with zeros on the left.
L Q(w) scans the first cell of X(w) in state C, just to the right of L.
L D(w), L E(w), L F(w) scan the final cell of L in the corresponding state
with X(w), 1 X(w), 11 X(w) respectively to their right. D requires w nonempty.
The normalized table implies the following disjoint local rules. Costs are
positive raw TM steps, including the terminal instruction for the last rule.

    Q(0v)    → D(1v)            1
    Q(1bv)   → P_b Q(v)        10+2b
    Q(1)     → E(0)            15
    Q(ε)     → F(ε)             5
    0D(v)    → E(v)             1
    1D(1v)   → E(0v)            3
    1D(0v)   → 0Q(1v)           3
    b1E(v)   → Q(bv)            1
    0E(v)    → F(v)             1
    1F(v)    → D(0v)            1
    00F(v)   → 0Q(1v)           2
    010F(v)  → 10Q(1v)          4
    110F(v)  → HALT             3

Here P_b=10b010. In arrow formulas, a common left context is untouched
unless explicitly marked **blank**; ⇒ is any finite number of safe rewrites.
All fixed local rules can be checked by expanding the actual cells.
The remainder avoids the 110F case by deriving positive return paths.

Let U=10, J=110, L_b=10b0, P_b=L_b U. The control abbreviations are
A(w)=U F(0w), C(w)=1 E(w); they are not additional machine states.
Extend B(b)=P_b, D₂(b)=0!b and E₂(b)=!b!b to words by concatenation,
where !b=1−b. Let I(b) concatenate 1bᵢ and append one terminal 1.
The local table gives

    P_b D(w) ⇒ D(0!b w)             U D(w) ⇒ C(w)
    P_b C(0w) ⇒ C(0 E₂(b) w)       J D(w) ⇒ Q(1w)
    P_1 C(y) ⇒ C(00y)              P_0 C(y) ⇒ U Q(10y)
    P_0 E(w) ⇒ A(w)                P_1 E(w) ⇒ E(00w)
    P_b A(w) ⇒ L_b J Q(10w)        L_b C(y) ⇒ D(0!b y)
    L_0 D(0v) ⇒ A(v)               L_1 D(0v) ⇒ E(00v)
    L_1 A(w) ⇒ U J Q(10w)          Q(I(b)) ⇒ B(b) E(0).

On **blank** left, D(v) ⇒ Q(1v) and C(y) ⇒ Q(0y). The `Kernel` fields in
`Word.lean` select the particular consequences needed for this proof. Each
is established directly in `Machine.lean`, for all three actual tables and
arbitrary contexts, so the Lean development need not trust this exposition.

## 2. One counter and its exact endpoint

Define d(u) unless u=I(b) for some b.

* If u=(1b₁)…(1bₘ)0v, set d(u)=D₂(b₁…bₘ)1v. In this case
  Q(u) ⇒ D(d(u)) by pushing and unwinding m blocks.
* If u=(1b₁)…(1bₘ) has even length, m>0, set
  d(u)=D₂(b₁…bₘ₋₁) 0^(3+bₘ). Put d(ε)=00.

In all defined cases P_1 Q(u) ⇒ D(00 d(u)): besides the first case
this uses P_1 F(ε) ⇒ D(0000), P_1 P_0 F(ε) ⇒ D(00000)
and P_1 P_1 F(ε) ⇒ D(000000). More explicitly, for m>1 the last
two blocks are handled by P_b P_c F(ε) ⇒ D(0!b 0^(3+c)), then unwind.
These are finite local computations, not extrapolation from a trace.

Write T(u)−1 for the number of d operations before reaching I(β(u)).
For nonempty u of length 2n+e (e=0 or 1), let x=Σ u₂ᵢ 2ⁱ and
qᵢ=[u₂ᵢ₊₁=u₂ᵢ₊₂] wherever both bits exist. Then

    e=1:            T=2^(n+1)−x,   β=q₀…qₙ₋₁
    e=0, last=0:    T=3·2^n−x,     β=q₀…qₙ₋₂ 1
    e=0, last=1:    T=7·2^n−x,     β=q₀…qₙ₋₂ 11.

Also T(ε)=7, β(ε)=1. Indeed, before a carry past the end, d increments
x by one. Each carry into even digit i+1 toggles odd digit i, so qᵢ
does not change. At even overflow, all even digits were one; d makes
all even digits zero, complements each old odd digit except the last,
and writes the given zeros. If the last digit was zero we now have odd
length 2n+1. Otherwise we have even length 2n+2 ending in zero;
one further even overflow gives odd length 2n+3. This gives the three
rows, including preservation of q and the appended ones. In particular:

* d lowers T by one and preserves β. The first bit of a nonempty u
  is T(u) mod 2, even at T=1.
* For even length (including zero) β ends in one and
  T(u)−1 ≥ 2·2^|β(u)|.
* For any common even-length prefix c of 2m bits before **nonempty** u,
  T(cu)=2^m T(u)−Σ c₂ᵢ 2ⁱ; β(cu) appends β(u) after the m equality
  bits computed across c and the first bit of u.

For blank left, the useful consequence is

    Q(U^k 11 u) ⇒ Q(U^(k+T(u)−1) 11 I(β(u))).

Each d step here first gives D((01)^k 00 d(u)), hence blank
Q(U^(k+1) 0 d(u)), then Q(U^(k+1) 11 d(u)). We denote the resulting
kind of critical configuration by X_a[b]=Q(U^a 11 I(b)).
With arbitrary left context X_a[b] ⇒ P_0^a B(1b) E(0).

## 3. The reachable invariant

Write N_b=2^|b|. Only words b empty or ending in one are used below.
Define a **partial** threshold t and a word f recursively:

    t(ε)=6, f(ε)=1
    t(0^r 1c)=2^(r+1) (t(c)−r)
    f(0^r 1c)=0^r (1−r mod 2) f(c)

where the last two lines require t(c) defined and r<t(c); the digit
in parentheses is 1−(r mod 2). Call b valid when t(b) is defined.
A word in R has only even zero runs, i.e. belongs to ( (00)* 1 )*.

**Invariant:** blank X_a[b] with a≥1, b ending in one, and

    if b is valid, then t(b)−a < 4 N_b.

No upper bound on a or on the zero runs is assumed. In particular an
invalid b is allowed. We will return to this set in finitely many
positive steps, not necessarily at the first machine visit to state C.

Basic facts, by induction:

1. For valid b, t(b)≥6 is even and is a multiple of four for b nonempty.
   f(b) belongs to R and |f(b)|=|b|+1. An odd run absorbs its following
   1, becoming an even run which may merge with the next one.
2. For valid z∈R, f(z)=z1 is valid and t(z1)=t(z)+6 N_z.
3. For valid b, if f(b) is valid then t(f(b))≠t(b). At ε this is clear.
   An even run preserves inequality through the same affine map on both
   arguments; validity of the extended word implies validity of the
   suffix. At an odd run r the new t(b)/2^(r+1) is odd, while f(b)
   starts with at least r+1 zeros so t(f(b)) is divisible by 2^(r+2).
4. If αw is valid and w ends in one, then w is valid and
   t(αw)≤2^|α| t(w). Strip initial 1s using t(1w)=2t(w) and strip a
   zero from a leading run r≥1 using
   t(0^r 1c)=2t(0^(r−1)1c)−2^(r+1).

## 4. Evaluating a valid word

For a valid b there is a nonempty u_b with

    B(1b) E(0) ⇒ E(0u_b),   T(u_b)=t(b),  β(u_b)=f(b).
    X_j[b] ⇒ A(U^(j−1) 0 d^(j−1)(u_b))     (1≤j≤t(b)).

For ε take u_ε=00. To see the induction, put w=U^k 0v. Directly

    J Q(10w) ⇒ Q(U^(k+1) 11 v) ⇒ P_0^(k+1) P_1 Q(v).

Indeed Q(10w) ⇒ D((01)^(k+1)1v) and J D returns Q.
If d(v) exists, P_b A(w) therefore gives L_b D((01)^(k+1)00 d(v)),
i.e. A(U^(k+1)0 d(v)) for b=0 or E(00 U^(k+1)0 d(v)) for b=1.
Consequently u_(0^r 1c)=(01)^r 00 d^r(u_c), including the case r=0
using P_1 E directly. The even-prefix formulas of §2 give t and f as
stated. The second line follows by the same zero-block induction.

If the invariant holds and a≤t(b), let v=d^(a−1)(u_b). Then
T(v)−1=t(b)−a < 4 N_b = 2 N_f(b). By §2 v must be odd length.
On blank left, A(U^(a−1)0v) ⇒ U Q(U^a 0v) ⇒ C((01)^a1v)
⇒ Q(0(01)^a1v) ⇒ Q(11(01)^a1v). This has an **even** payload.
By §2 its next X has b′ ending in one and a′≥2 N_b′. For any valid
word t(b′)≤6 N_b′ by the recursion; in fact t(b′)<6N_b′ unless it is
all ones. For the possible equality a′=2N_b′, the first counter sat
immediately (x maximal) with last bit zero. Here the payload begins
with 0 since a≥1, hence x is not maximal. Thus a′>2N_b′ and the
strict invariant follows. This same strictness will be checked below.

## 5. Every overflow reduces to a small set of outputs

For all remaining cases we reach

    B(s) A(U^(h−1) 0 I(z)),   h=t(y), z=f(y)∈R,

with s nonempty and y valid. Indeed, if b is valid and a>t(b), take
y=b, s=0^(a−h). Otherwise take the rightmost failed validity test in
b=p 0^r 1y with y valid and r≥h; p is empty or ends in one. Then
s=0^a 1p 0^(r−h). Both follow from §4. In either case s starts with 0.

The last symbol i of s, on applying P_i, gives L_i X_h[z] by the
J Q identity. There are only two kinds of subcall, by §3.

### 5.1. Upper subcall: z valid with g=t(z)>h

By §4, X_h[z] ⇒ A(U^(h−1)0v) with v=d^(h−1)(u_z). Thus v starts
with 1, d=d(v) exists and starts with 0; here and below a stand-alone
letter d in a word denotes this payload, not the operation. We have

    T(v)=g−h+1, T(d)=g−h, β(v)=β(d)=f(z)=z1.

For the last symbol 1, L_1 A(U^(h−1)0v) ⇒ U P_0^h P_1 Q(v)
⇒ C((01)^h 00 d). For last symbol 0, L_0 A(U^(h−1)0v)
⇒ C(U^h 11v); this follows from L_0 A(w) ⇒ 10010 Q(10w)
and the D rule. An additional P_0 gives U P_0^(h+1) P_1 Q(v)
⇒ C((01)^(h+1)00 d), whereas an additional P_1 gives C(00 U^h 11 v).
Unwind any remaining B(λ) using P_i C(0w). The full list is

    s=λ1    ⇒ C(0 E₂(λ) U^h     0 d)
    s=λ00   ⇒ C(0 E₂(λ) U^(h+1) 0 d)
    s=λ10   ⇒ C(0 E₂(λ) 0 U^h 11 v)
    s=0     ⇒ C(U^h 11 v).

### 5.2. Lower subcall: z invalid or t(z)<h

Here X_h[z] ⇒ C(Y) with

    Y=0 E₂(λ) U^m 0 d,     λ starts with 00,  |Y| odd.

The parameters inside Y obey the first or second line of §5.1 with
a possibly different valid y₀∈R, h₀=t(y₀), z₀=y₀1,
g₀=h₀+6 N_y₀, m=h₀ or h₀+1. To see this, if z is valid, take y₀=z.
Then h−h₀≥4 by divisibility (z is nonempty; y=ε would be the upper
case). Use §5.1 on s₀=0^(h−h₀). If z is invalid, write
z=p₀ 0^r 1y₀ at the rightmost failure. Every zero run is even, so
r−h₀ is zero or at least two. Apply §5.1 with
s₀=0^h 1p₀ 0^(r−h₀). This ends in 1 or 00; the unconsumed prefix λ
still starts with at least two zeros. In both cases
T(d)−1=6 N_y₀−1 < 2 N_f(z₀) = 8 N_y₀, so d and Y are odd by §2.

Applying L_i to C(Y) gives D(0!i Y); unwinding the rest gives D(D₂(s)Y).
No recursive appeal to §5.2 was needed: y₀∈R guarantees an upper subcall.

## 6. Returning the outputs to the invariant

For C(Y), blank left gives Q(0Y) ⇒ Q(11Y). Let b₀=β(Y) and
a₀=T(Y)−1. In the first three lines of §5.1 let L=|λ|,
x=Σ (1−λᵢ) 2ⁱ, and m=h or h+1 as appropriate. Substitution into §2
gives the following exact table:

    Y=0 E₂(λ) U^m 0 d : b₀=1^L 0^m 1 f(z), a₀=2^(L+m+1)(g−h)−2x−1
    Y=0 E₂(λ) 0 U^h 11 v : b₀=1^L 0^(h+1) 1 f(z),
                           a₀=2^(L+h+2)(g−h)+2^(L+1)−2x−1
    Y=U^h 11 v : b₀=0^h 1 f(z), a₀=2^(h+1)(g−h).

For example in the first line, the L doubled complementary bits give
L agreements; the shifted U bits give m disagreements; the 0 before d
agrees with d's first bit. In the second line there is one extra
disagreement and the 1 before v agrees with v's first bit. In the last
line all h+1 prefix counter bits are 1. In all cases a₀≥1, b₀ ends
in one and is valid because t(f(z))=g+6N_z and m≤h+1<g. Hence

    t(b₀)=2^(L+m+1)(g+6N_z−m),   N_b₀=2^(L+m+1)·2N_z

with L=0,m=h for the last line. Subtraction gives
t(b₀)−a₀ ≤ 3N_b₀+2^(L+1)−1 < 4N_b₀. This proves the C returns.

For D(D₂(s)Y) in §5.2, if s=0^k, blank left returns
Q(U^(k+1) Y[1:]). Since Y starts with 011 and has odd length, this is
Q(U^(k+1) 11 u) for **even** u. The next a′=k+T(u)>2N_b′ by §2.
Otherwise write s=0^k 1α. Blank left returns
Q(U^(k+1) 0 D₂(α)Y) ⇒ Q(U^(k+1) 11 D₂(α)Y).
Compute a₀,b₀ for Y by the first line of the table with the parameters
of §5.2. The new numbers are

    a′=k+2^|α|(a₀+1),  b′=α b₀.

Indeed all prepended counter bits are zero and the digit following
D₂(α) is also zero. The new word ends in one. If it is valid, §3(4)
bounds t(b′)−a′ by 2^|α| (t(b₀)−a₀) < 4N_b′. This completes closure.

## 7. Entrances and conclusion

The three entry points below are obtained by direct raw steps from
the all-zero initial tape in state A. No accelerating identity is used
to reach these three configurations. See `Trace.lean` for the exact
finite checkpoints and proofs, each by expansion of the literal operations.

| Row | Raw steps | Configuration |
|---:|---:|---|
|59|882|X₆[1]|
|348|1,123|X₇[1]|
|73|5,515|Q(11 010101010101010101010110010101000)|

The first two meet the invariant since t(1)=12 and 12−6<8. For row 73,
the 33-bit payload has T=129024 and β=0000000000110001, hence the next
critical configuration is X₁₂₉₀₂₃[0000000000110001]. The threshold for
this word is 176128 and 176128−129023=47105<4·65536. All three
threshold witnesses are checked in `Entrance.lean`.

Every return contains a positive number of safe machine steps. Iterating
the closed set gives arbitrarily late non-halted configurations from
blank. A halted machine would stay stopped, so no step can halt.
There is no inference from a bounded simulation or an asymptotic ratio.
The stronger statement for arbitrary Q(w) is not asserted.

## 8. What the prover actually checks

* `Machine.lean` gives a literal transition table, a zipper presentation
  of a blank-padded tape and positive reachability. `Tape.lean` supplies a
  separate string parser and a tape represented by a function from integers
  to bits. It proves their step-by-step agreement for arbitrary time.
* `Counter.lean` describes the nonempty payloads needed after the three
  raw entrances. Its inductive `Sat` relation is the pairwise recurrence
  T(iju)=2T(u)−i, β(iju)=[j=u₀]β(u) for nonempty u, with six base
  cases. `Sat.next` gives a positive local reduction when T>1.
* `Threshold.lean` proves the partial threshold properties, uniqueness,
  and the decomposition at the rightmost failed test.
  `EvalBlock.lean` gives the exact reductions of §4.
* `Return.lean` uses a slightly shorter argument than the closed formulas
  in §6. Prefixing the output by one extra agreement bit at a time
  increases a to at least 2a−1. If h<a+4N, then 2h<(2a−1)+8N
  by integrality. The argument for an arbitrary prefix uses the same
  bound and the threshold drop lemma.
* `Upper.lean` and `Closure.lean` check all overflow cases, including
  invalid thresholds and both forms of the D return. `Main.lean`
  proves the three zipper theorems and `Raw.lean` transfers them to
  the literal machine strings on the integer-indexed tape. The final
  claims quantify over all natural times, not just visited checkpoints.
