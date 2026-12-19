import DensePrimePathSlots
import DensePrimePathBitBalance
import DensePrimeLiftRealization

/-! Convert two sums of colour/carry increments into compatible high bits
on the directed path.  The cut has separate incoming and outgoing slots. -/

namespace DensePrime.PathPhases

open DensePrime.BinaryCarry DensePrime.LiftRealization
open DensePrime.PathBitBalance

def toBit (x : ZMod 2) : Bool := decide (x = 1)

@[simp] theorem val_toBit (x : ZMod 2) : bitVal (toBit x) = x :=
  (by decide : ∀ y : ZMod 2, bitVal (toBit y) = y) x

@[simp] theorem toBit_val (b : Bool) : toBit (bitVal b) = b := by
  cases b <;> decide

theorem double_zero (x : ZMod 2) : x+x=0 := by
  have h : (2:ZMod 2)=0 := by decide
  rw [← two_mul,h,zero_mul]

theorem cancel_dup (x y : ZMod 2) : x+(x+y)=y := by
  rw [← add_assoc,double_zero,zero_add]

theorem segment_self (a : Nat) (d : Nat → ZMod 2) : segment a a d = 0 := by
  simp [segment]

theorem segment_succ {a b : Nat} (hab : a ≤ b) (d : Nat → ZMod 2) :
    segment a (b+1) d = segment a b d + d b := by
  have hi : Finset.Ico a (b+1) = insert b (Finset.Ico a b) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hn : b ∉ Finset.Ico a b := by simp [Finset.mem_Ico]
  simp [segment,hi,Finset.sum_insert,hn,add_comm]

theorem phases_for_segments {c t : Nat} (hc : 0 < c) (ht : c < t)
    (d : Nat → ZMod 2) (r₀ rt c₀ cs : Bool)
    (hleft : segment 0 c d = bitVal cs + bitVal (!c₀))
    (hright : segment c t d = bitVal (!r₀) + bitVal rt) :
    ∃ phase : Nat → Bool, phase 0 = cs ∧ phase t = rt ∧
      ∀ j, j < t →
          bitVal (if j = c then !r₀ else phase j) +
          bitVal (if j+1 = c then !c₀ else phase (j+1)) = d j := by
  let L : Nat → ZMod 2 := fun j => bitVal cs + segment 0 j d
  let R : Nat → ZMod 2 := fun j => bitVal (!r₀) + segment c j d
  let p : Nat → Bool := fun j => toBit (if j<c then L j else R j)
  have hL₀ : L 0 = bitVal cs := by simp only [L,segment_self,add_zero]
  have hLc : L c = bitVal (!c₀) := by simp only [L,hleft,cancel_dup]
  have hRc : R c = bitVal (!r₀) := by simp only [R,segment_self,add_zero]
  have hRt : R t = bitVal rt := by simp only [R,hright,cancel_dup]
  have hLstep (j : Nat) : L (j+1)=L j+d j := by
    simp only [L,segment_succ (Nat.zero_le j),add_assoc]
  have hRstep (j : Nat) (h : c≤j) : R (j+1)=R j+d j := by
    simp only [R,segment_succ h,add_assoc]
  have hp₀ : p 0=cs := by simp only [p,if_pos hc,hL₀,toBit_val]
  have hpt : p t=rt := by simp only [p,if_neg (by omega : ¬t<c),hRt,toBit_val]
  refine ⟨p,hp₀,hpt,?_⟩
  intro j _
  by_cases h : j<c
  · have hn : j≠c := by omega
    have hr : bitVal (if j=c then !r₀ else p j) = L j := by
      simp only [if_neg hn,p,if_pos h,val_toBit]
    have hz : bitVal (if j+1=c then !c₀ else p (j+1)) = L (j+1) := by
      by_cases h₁ : j+1=c
      · simp only [h₁,hLc,if_true]
      · have h₂ : j+1<c := by omega
        simp only [if_neg h₁,p,if_pos h₂,val_toBit]
    rw [hr,hz,hLstep,cancel_dup]
  · have he : c≤j := by omega
    have h₂ : ¬j+1<c := by omega
    have hz₀ : j+1≠c := by omega
    have hr : bitVal (if j=c then !r₀ else p j) = R j := by
      by_cases h₁ : j=c
      · simp only [h₁,hRc,if_true]
      · simp only [if_neg h₁,p,if_neg h,val_toBit]
    have hz : bitVal (if j+1=c then !c₀ else p (j+1)) = R (j+1) := by
      simp only [if_neg hz₀,p,if_neg h₂,val_toBit]
    rw [hr,hz,hRstep j he,cancel_dup]

end DensePrime.PathPhases

namespace DensePrime.PathSlots

open DensePrime.BinaryCarry

def encoded {h c : Nat} (V : Nat → Nat) (s cutBit : Bool) (phase : Nat → Bool)
    (e : Edge h c) : Nat := encode h (V (index s e)) (bit s cutBit phase e)

private theorem eq_of_avoids_not (a b : Bool) (hab : a ≠ !b) : a=b := by
  cases a <;> cases b <;> simp_all

private theorem eq_not_of_avoids (a b : Bool) (hab : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem encoded_injective {h c : Nat} (V : Nat → Nat) (s cutBit : Bool)
    (p : Nat → Bool) (hv : ∀ i, i<h → V i<h)
    (hinj : ∀ {i j}, i<h → j<h → V i=V j → i=j) :
    Function.Injective (encoded (h:=h) (c:=c) V s cutBit p) := by
  intro i j he
  obtain ⟨hb,hbit⟩ := encode_inj (hv _ (index_lt s i)) (hv _ (index_lt s j)) he
  exact slots_injective s cutBit p i j (hinj (index_lt s i) (index_lt s j) hb) hbit

theorem encoded_range {h c : Nat} (hc : 0<c) (ht : c<h-1) (V : Nat → Nat)
    (s b : Bool) (p : Nat → Bool) (hv : ∀ i, i<h → V i<h)
    (hinj : ∀ {i j}, i<h → j<h → V i=V j → i=j)
    (honto : ∀ a, a<h → ∃ i, i<h ∧ V i=a) (x : Nat) :
    (x<2*h ∧ x≠encode h (V c) (!b) ∧ x≠encode h (V (endHole h s)) (p (endHole h s))) ↔
    ∃ e : Edge h c, encoded V s b p e = x := by
  have hhc : c<h := by omega
  have hhe : endHole h s < h := by cases s <;> simp [endHole] <;> omega
  constructor
  · rintro ⟨hx,hxc,hxe⟩
    obtain ⟨u,bx,hu,he⟩ := encode_surj hx
    obtain ⟨i,hi,hVi⟩ := honto u hu
    have hm : mask h c s b p i bx := by
      constructor
      · intro h
        have hne : bx ≠ !b := by
          intro heq
          apply hxc
          rw [← he, ← hVi,h,heq]
        exact eq_of_avoids_not _ _ hne
      · intro h
        have hne : bx ≠ p i := by
          intro heq
          apply hxe
          rw [← he, ← hVi,heq,h]
        exact eq_not_of_avoids _ _ hne
    obtain ⟨e,hei,heb⟩ := slots_onto hc ht s b p bx hi hm
    exact ⟨e,by simpa only [encoded,hei,heb,hVi] using he⟩
  · rintro ⟨e,rfl⟩
    have hi := index_lt s e
    have hm := holds_mask s b p e
    refine ⟨encode_lt (hv _ hi) _,?_,?_⟩
    · intro he
      obtain ⟨hu,hb⟩ := encode_inj (hv _ hi) (hv _ hhc) he
      have heq := hinj hi hhc hu
      have hc' := (hm.1 heq).symm.trans hb
      cases b <;> simp at hc'
    · intro he
      obtain ⟨hu,hb⟩ := encode_inj (hv _ hi) (hv _ hhe) he
      have heq := hinj hi hhe hu
      have hbit := (hm.2 heq).symm.trans hb
      rw [heq] at hbit
      cases h : p (endHole h s) <;> simp [h] at hbit

#print axioms DensePrime.PathPhases.phases_for_segments
#print axioms encoded_injective
#print axioms encoded_range

end DensePrime.PathSlots
