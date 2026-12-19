import CubeCore
import PairAllocation


namespace Sun34.Cube

private def pack : ℕ → (ℕ→ℕ) → ℕ
  | 0, _ => 0
  | k+1, v => v 0+8*pack k (fun j => v (j+1))

private theorem pack_lt (k : ℕ) (v : ℕ→ℕ) (hv : ∀ j, v j<8) : pack k v<8^k := by
  induction k generalizing v with
  | zero => simp [pack]
  | succ k ih =>
    have h := ih (fun j=>v (j+1)) (fun _ => hv _)
    have := hv 0
    rw [pack,pow_succ]
    omega

private theorem get_pack (k j : ℕ) (v : ℕ→ℕ) (hv : ∀ j,v j<8) :
    digit (pack k v) j=if j<k then v j else 0 := by
  induction k generalizing j v with
  | zero => simp [pack,digit]
  | succ k ih =>
    cases j with
    | zero =>
      have := hv 0
      simp [pack,digit,Nat.mod_eq_of_lt (hv 0)]
    | succ j =>
      have hdiv : (v 0+8*pack k (fun l=>v (l+1)))/8=pack k (fun l=>v (l+1)) := by
        have := hv 0; omega
      rw [digit,pack,pow_succ, Nat.mul_comm (8^j) 8,←Nat.div_div_eq_div_mul,hdiv]
      simpa [digit] using ih j (fun l=>v (l+1)) (fun _=>hv _)

private theorem xor_bound {u v : ℕ} (hu : u<8) (hv : v<8) : u ^^^ v<8 :=
  (by decide : ∀ x y : Fin 8,x.val ^^^ y.val<8) ⟨u,hu⟩ ⟨v,hv⟩

theorem color_model {n : ℕ} (t : Fin n→ℕ) (ht : ∀ i, t i<8)
    (pairs : ∀ j : Fin (n/2), t (Pairs.pos j 0)=t (Pairs.pos j 1)) :
    ∃ b k, k<8^((n-1)/2) ∧ ∀ i : Fin n, t i ^^^ b=digit k (i.val/2) := by
  by_cases hn : n=0
  · subst n; exact ⟨0,0,by decide,fun i => i.elim0⟩
  let b := t ⟨n-1,by omega⟩
  let v (j : ℕ) := if h:2*j<n then t ⟨2*j,h⟩ ^^^ b else 0
  have hv : ∀ j, v j<8 := by
    intro j; dsimp [v]; split
    · exact xor_bound (ht _) (ht _)
    · decide
  let k := (n-1)/2
  refine ⟨b,pack k v,pack_lt k v hv,fun i => ?_⟩
  rw [get_pack k (i.val/2) v hv]
  have hi := i.isLt
  have center : 2*(i.val/2)<n := by omega
  have eqspan {j : ℕ} (j0 : 2*j<n) (j1 : 2*j+1<n) :
      t ⟨2*j,j0⟩=t ⟨2*j+1,j1⟩ := by
    have e := pairs ⟨j,by omega⟩
    simpa [Pairs.pos] using e
  have first : t i=t ⟨2*(i.val/2),center⟩ := by
    by_cases h : i.val=2*(i.val/2)
    · exact congrArg t (Fin.ext h)
    · have hi1 : i.val=2*(i.val/2)+1 := by omega
      exact (congrArg t (Fin.ext hi1)).trans (eqspan center (by omega)).symm
  split
  · simp [v,center,first]
  · have hc : i.val/2=(n-1)/2 := by dsimp [k] at *; omega
    have last : b=t ⟨2*((n-1)/2),by omega⟩ := by
      by_cases he : n-1=2*((n-1)/2)
      · exact congrArg t (Fin.ext he)
      · have he' : n-1=2*((n-1)/2)+1 := by omega
        exact (congrArg t (Fin.ext he')).trans (eqspan (by omega) (by omega)).symm
    have eb : t i=b := by simpa [hc] using first.trans (by simpa [hc] using last.symm)
    simp [eb]

#print axioms color_model
end Sun34.Cube