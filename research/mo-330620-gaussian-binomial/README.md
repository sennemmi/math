# MO #330620: Coefficientwise Gaussian Binomial Inequality for `(j, k) = (2, 3)`

A complete, zero-`sorry`, zero-external-assumption Lean 4.33.1 + Mathlib formalization of the `(j, k) = (2, 3)` infinite family for Per Alexandersson's coefficientwise Gaussian binomial inequality conjecture ([MathOverflow #330620](https://mathoverflow.net/questions/330620)).

## Main Verified Theorem

For all integers `0 ≤ a ≤ b` with `0 < b` and every degree `i : ℕ`:

$$[q^i]\, q^{3a(b-a)} \binom{2b}{2a}_q^3 \;\le\; [q^i]\, \binom{3b}{3a}_q^2$$

Declared in [`Proof/J2K3GaussianVerified.lean`](Proof/J2K3GaussianVerified.lean) as:
- `QWordSwitch.gaussian_j2k3_all` (all degrees `i : ℕ`, including `i < 3*a*(b-a)`)
- `QWordSwitch.gaussian_j2k3` (shifted degrees `3*a*(b-a) ≤ i`)
- `QWordSwitch.target_j2k3` (specialized to `1 ≤ a`, `2*a ≤ b`, `3*a*(b-a) < i`)

See [`J2K3-FullFamily.md`](J2K3-FullFamily.md) for the human-readable combinatorial proof via centered-height prefix/suffix splicing and exact 4-case marker encoding on binary words.

## Scope Note

This establishes the complete all-degree `(j, k) = (2, 3)` family for every `a ≤ b`. It does **not** settle the full conjecture for arbitrary `(j, k)`.

## Verification

Verified under Lean `v4.33.1` with Mathlib `v4.33.1`:
- `lake build J2K3GaussianVerified` (or `lake env lean Proof/J2K3GaussianVerified.lean`) exits `0`
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms
- `#print axioms QWordSwitch.gaussian_j2k3_all` reports only `[propext, Classical.choice, Quot.sound]`
