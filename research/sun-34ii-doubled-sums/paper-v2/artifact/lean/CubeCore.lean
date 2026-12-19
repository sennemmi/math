import ListQuota
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega

/-! Kernel-checkable certificates for the three-dimensional elementary
2-group. Each witness is a small natural encoding actual assigned shifts.
All decoding, multiplicities and injectivity checks are proved below. -/
namespace Sun34.Cube
open List

def rows (mask : ℕ) := (List.range 8).filter (fun j => mask.testBit j)
def digit (w j : ℕ) := (w/8^j)%8

def Match {I J : Type*} (x : I→ℕ) (t : J→ℕ) : Prop :=
  ∃ e : I ≃ J, Function.Injective fun i => x i ^^^ t (e i)

def fixed (mask key : ℕ) : Prop :=
  Match (rows mask).get (fun j : Fin (rows mask).length => digit key (j.val/2))

/-- Structural insertion sort, unlike mergeSort it transparently normalizes in the kernel. -/
private def ins (a:ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::l => if a≤b then a::b::l else b::ins a l
private def sort0 : List ℕ→List ℕ
  | []=>[]
  | a::l=>ins a (sort0 l)
private theorem insPerm (a:ℕ) (l:List ℕ) : (ins a l).Perm (a::l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
    simp only [ins]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap _ _ _)
private theorem sortPerm (l:List ℕ) : (sort0 l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (insPerm a _).trans (ih.cons a)

def check (mask key wit : ℕ) : Bool :=
  let x := (rows mask).get
  let d := fun j : Fin (rows mask).length => digit wit j.val
  let t := fun j : Fin (rows mask).length => digit key (j.val/2)
  decide (sort0 (List.ofFn d)=sort0 (List.ofFn t) ∧
    (List.ofFn fun j => x j ^^^ d j).Nodup)

theorem of_check (mask key wit : ℕ) (ok : check mask key wit=true) : fixed mask key := by
  let x := (rows mask).get
  let d := fun j : Fin (rows mask).length => digit wit j.val
  let t := fun j : Fin (rows mask).length => digit key (j.val/2)
  have h : sort0 (List.ofFn d)=sort0 (List.ofFn t) ∧
      (List.ofFn fun j => x j ^^^ d j).Nodup := of_decide_eq_true ok
  have perm : (List.ofFn d).Perm (List.ofFn t) := (sortPerm _).symm.trans (h.1 ▸ sortPerm _)
  obtain ⟨e,he⟩ := ListQuota.reindexFn perm
  refine ⟨e,?_⟩
  intro i j hij
  apply (List.nodup_ofFn.mp h.2)
  change x i ^^^ t (e i)=x j ^^^ t (e j) at hij
  simpa only [he] using hij

theorem translate {I J : Type*} {x : I→ℕ} {t : J→ℕ} (v : ℕ)
    (h : Match x (fun j => t j ^^^ v)) : Match x t := by
  obtain ⟨e,he⟩ := h
  refine ⟨e,fun {i j} hij => he ?_⟩
  change x i ^^^ (t (e i) ^^^ v)= x j ^^^ (t (e j) ^^^ v)
  simpa only [← Nat.xor_assoc] using congrArg (· ^^^ v) hij

theorem transport {I J K L : Type*} {x : I→ℕ} {t : J→ℕ} {y : K→ℕ} {v : L→ℕ}
    (a : I ≃ K) (b : J ≃ L) (ha : ∀ i, x i=y (a i)) (hb : ∀ j, t j=v (b j))
    (h : Match y v) : Match x t := by
  obtain ⟨e,he⟩ := h
  refine ⟨a.trans (e.trans b.symm),fun {i j} hj => a.injective (he ?_)⟩
  simpa only [ha,hb,Equiv.trans_apply,Equiv.apply_symm_apply] using hj

def flagMask (b : Fin 8→Bool) : ℕ := ((List.finRange 8).map fun i => if b i then 2^i.val else 0).sum
private theorem flag_lemma : ∀ b : Fin 8→Bool, flagMask b<256 ∧
    rows (flagMask b)=((List.finRange 8).filter b).map Fin.val := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 5000000 in
    decide

theorem row_model {n : ℕ} (x : Fin n→ℕ) (hx : Function.Injective x) (h8 : ∀i,x i<8) :
    ∃ mask : Fin 256, ∃ e : Fin n ≃ Fin (rows mask.val).length, ∀ i, x i=(rows mask.val).get (e i) := by
  classical
  let b (j:Fin 8) : Bool := decide (j.val∈List.ofFn x)
  obtain ⟨hm,hrows⟩ := flag_lemma b
  let m : Fin 256 := ⟨_,hm⟩
  have per : (List.ofFn x).Perm (rows m.val) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hx) (List.nodup_range.filter _)).mpr
    intro z
    change z∈List.ofFn x ↔ z∈rows (flagMask b)
    rw [hrows]
    constructor
    · intro hz
      have ⟨i,hi⟩ := List.mem_ofFn.mp hz
      let j : Fin 8 := ⟨z,by simpa [←hi] using h8 i⟩
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,by change decide (z∈List.ofFn x)=true; exact decide_eq_true hz⟩,rfl⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact of_decide_eq_true (List.mem_filter.mp hj).2
  have per' : (List.ofFn x).Perm (List.ofFn (rows m.val).get) := by simpa using per
  obtain ⟨e,he⟩ := ListQuota.reindexFn per'
  exact ⟨m,e,fun i => (he i).symm⟩

#print axioms of_check
#print axioms row_model
end Sun34.Cube