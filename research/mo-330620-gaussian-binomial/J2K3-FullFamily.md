# Complete (j,k)=(2,3) family: binary-word injection

Let b=a+c. Take a tuple of three labelled binary words, each of length
2b with 2a ones. Construct a tuple of two labelled binary words, each
of length 3b with 3a ones, in a way that increases the total number of
horizontal-before-vertical pairs (ones before zeros) by exactly 3ac.
This proves the all-degree coefficient inequality for (j,k)=(2,3),
for every a,c, not merely the bounds demanded by H1.

## Centered weight / splicing

For a word W of length tb with ta ones write
H_W(l)=b*numberOfOnes(W[:l])-a*l for 0<=l<=tb.
The centered number of inversions is sum(H_W(l),1<=l<=tb)/b.
Balanced concatenation (joining words with both ends at height zero)
preserves the multiset of these heights and adds centered weights.

For two length 2b words A,B let u=H_A(b)/b and v=H_B(b)/b.
If u,v are nonzero of the same sign, compare H_A(b+l) and H_B(l),
for 0<=l<=b. Their difference divided by b starts at u, ends at
-v, and changes each step by -1, 0, or 1. Therefore there is a
first equality at a unique earliest 0<l<b. Swap suffixes at that
equality. This makes the long word A[:b+l]B[l:] and short word
B[:l]A[b+l:], of lengths 3b and b, with 3a and a ones.
It preserves the multisets of heights and hence centered weight.
At macro-prefix times b and 2b the long word has heights bu,bv,
both nonzero; in particular it has no zero at either internal
macro boundary. The switch is reversible when the long and short
words are known: compare their heights at b+x and x and take the
first equality; up to that equality the prefixes still agree with
those of A,B.

## Exact case encoding

Say an input row is nonzero when its internal macro height H(b) is
nonzero. A zero input row may contain arbitrary bits: it splits into
two balanced words of length b, which are preserved as payloads.
For a nonzero input row W and a balanced payload F of length b, let
side 0 mean F followed by W, side 1 mean W followed by F. The output
row has one macro height zero and one nonzero, and the zero's
location detects the side. Use the binary codes (0,0),(0,1),(1,0).

* Three nonzero: choose the first same-sign pair, in lexicographic
  order (0,1),(0,2),(1,2). Switch those two original words. Encode
  the pair by assigning the long word to row 0 or 1, and the short
  payload to the left or right of the other original word (first
  and second code bits, respectively). The long row is uniquely
  recognizable from both macro heights nonzero; the other has
  exactly one macro height zero. The inverse recovers the pair and
  inverts the switch.
* Two nonzero: retain them in their original relative order. Split
  the omitted zero row into F,G and attach one payload to each
  nonzero word. The two side choices encode the missing row index.
  Both output rows have exactly one of their two macro heights zero.
* One nonzero: split the other two rows into the four length b
  payloads, in original row order. Attach the first payload to
  the nonzero row, and concatenate the remaining three. The row and
  side choices encode the original nonzero row index. The inverse
  recognizes the sole row with a nonzero macro height.
* None: split all three rows in original order, concatenate the first
  three payloads and the last three payloads. The inverse groups the
  six payloads in pairs. All macro heights are zero.

All four output marker patterns are disjoint. In every case the
centering sum is preserved; the left center is 9ac and the right
center is 6ac, giving the required difference 3ac. No construction
for arbitrary j,k is claimed. The simple two-row exchange generalizes
whenever there is an offset comparison with a first equality, but
scheduling enough such exchanges and encoding their choices remains
open at this point.
