import Mathlib

open scoped BigOperators

namespace DensePrime.SparseParseval

variable {G H I A F : Type*}
variable [Group G] [Fintype H] [One H] [DecidableEq H]
variable [Fintype I] [Fintype A] [Field F] [StarRing F]

/-- The nontrivial frequency vectors, with the trivial character numbered by 1. -/
def frequencies [DecidableEq I] : Finset (I → H) :=
  Fintype.piFinset fun _ : I => Finset.univ.erase 1

/-- Unnormalized Fourier coefficient over the finite sample space. -/
def coefficient (eval : H → G →* F) (sample : A → I → G) (χ : I → H) : F :=
  ∑ a : A, ∏ i : I, eval (χ i) (sample a i)

private theorem coordinate_selector [DecidableEq G] (eval : H → G →* F)
    (hid : ∀ x : G, eval 1 x = 1)
    (horth : ∀ x : G, (∑ χ : H, eval χ x) = if x = 1 then (Fintype.card H : F) else 0)
    (hunit : ∀ χ x, star (eval χ x) = eval χ x⁻¹)
    (x y : G) :
    (∑ χ ∈ (Finset.univ : Finset H).erase 1, eval χ x * star (eval χ y)) =
      (if x = y then (Fintype.card H : F) else 0) - 1 := by
  simp only [hunit, ← map_mul]
  have h := Finset.sum_erase_add (Finset.univ : Finset H)
    (fun χ => eval χ (x * y⁻¹)) (Finset.mem_univ (1 : H))
  rw [hid, horth] at h
  have hf : x * y⁻¹ = 1 ↔ x = y := by
    constructor
    · intro hh
      have hm := congrArg (fun z : G => z * y) hh
      simpa [mul_assoc] using hm
    · intro hh
      simp [hh]
  simp only [hf] at h
  linear_combination h

/-- A direct finite second-moment identity. Separation is represented by the
explicit orthogonality identity. No injection counts are assumed here. -/
theorem sparse_second_moment [DecidableEq I] [DecidableEq G]
    (eval : H → G →* F) (sample : A → I → G)
    (hid : ∀ x : G, eval 1 x = 1)
    (horth : ∀ x : G, (∑ χ : H, eval χ x) = if x = 1 then (Fintype.card H : F) else 0)
    (hunit : ∀ χ x, star (eval χ x) = eval χ x⁻¹) :
    (∑ χ ∈ (frequencies : Finset (I → H)),
        coefficient eval sample χ * star (coefficient eval sample χ)) =
      ∑ a : A, ∑ b : A, ∏ i : I,
          ((if sample a i = sample b i then (Fintype.card H : F) else 0) - 1) := by
  classical
  let W : (I → H) → A → A → F := fun χ a b =>
    ∏ i : I, eval (χ i) (sample a i) * star (eval (χ i) (sample b i))
  have he (χ : I → H) :
      coefficient eval sample χ * star (coefficient eval sample χ) =
        ∑ a : A, ∑ b : A, W χ a b := by
    unfold coefficient W
    simp only [star_sum, star_prod, Finset.sum_mul, Finset.mul_sum, Finset.prod_mul_distrib]
    exact Finset.sum_comm
  simp only [he]
  calc
    _ = ∑ a : A, ∑ χ ∈ (frequencies : Finset (I → H)), ∑ b : A, W χ a b :=
      Finset.sum_comm
    _ = ∑ a : A, ∑ b : A, ∑ χ ∈ (frequencies : Finset (I → H)), W χ a b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      change (∑ χ ∈ Fintype.piFinset (fun _ : I => (Finset.univ : Finset H).erase 1),
        ∏ i : I, eval (χ i) (sample a i) * star (eval (χ i) (sample b i))) = _
      calc
        _ = ∏ i : I, ∑ χ ∈ (Finset.univ : Finset H).erase 1,
            eval χ (sample a i) * star (eval χ (sample b i)) :=
          Finset.sum_prod_piFinset ((Finset.univ : Finset H).erase 1)
            (fun (i : I) (χ : H) => eval χ (sample a i) * star (eval χ (sample b i)))
        _ = _ := by simp only [coordinate_selector eval hid horth hunit]

/-- Specialize A to ordered injections; the caller can identify its cardinal as
the desired falling factorial. The theorem does not assert that counting formula. -/
theorem normalized_sparse_second_moment [DecidableEq I] [DecidableEq G]
    (eval : H → G →* F) (sample : A → I → G)
    (hid : ∀ x : G, eval 1 x = 1)
    (horth : ∀ x : G, (∑ χ : H, eval χ x) = if x = 1 then (Fintype.card H : F) else 0)
    (hunit : ∀ χ x, star (eval χ x) = eval χ x⁻¹)
    (N : ℕ) (hN : Fintype.card A = N) :
    (∑ χ ∈ (frequencies : Finset (I → H)),
        (coefficient eval sample χ / (Fintype.card A : F)) *
          star (coefficient eval sample χ / (Fintype.card A : F))) =
      (∑ a : A, ∑ b : A, ∏ i : I,
          ((if sample a i = sample b i then (Fintype.card H : F) else 0) - 1)) /
        (N : F)^2 := by
  simp only [hN, star_div₀, star_natCast, div_mul_div_comm, ← Finset.sum_div, ← pow_two]
  rw [sparse_second_moment eval sample hid horth hunit]

#print axioms sparse_second_moment
#print axioms normalized_sparse_second_moment

end DensePrime.SparseParseval
