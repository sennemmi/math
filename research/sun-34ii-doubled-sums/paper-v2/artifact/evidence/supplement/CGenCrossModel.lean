import Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Transfer between different subgroups using a single model orientation.
Only the doubles of within-block differences must be represented compatibly.
The model ambient group is Ω × (I → ZMod 2); the fresh tags disappear after doubling. -/
namespace Sun34.PaperC.Transfer
open Function
noncomputable section
open scoped Classical
variable {I G H Ω : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Ω]

structure Cover (H Ω : Type*) [AddCommGroup H] [AddCommGroup Ω] where
  e : H →+ Ω
  inj : Injective e
  half : H → Ω
  double_half : ∀ z, half z + half z = e z

def tag (K : AddSubgroup G) (a : I → G) (i : I) := QuotientAddGroup.mk' K (a i)

def rep (s : I → G) (K : AddSubgroup G) (v : Set.range (tag K s)) : I :=
  Classical.choose v.property

def base (K : AddSubgroup G) (s : I → G) (i : I) : I :=
  rep s K ⟨tag K s i,i,rfl⟩

theorem tag_base (K : AddSubgroup G) (s : I → G) (i : I) :
    tag K s (base K s i) = tag K s i :=
  Classical.choose_spec (show tag K s i ∈ Set.range (tag K s) from ⟨i,rfl⟩)
theorem same_base (K : AddSubgroup G) (s : I → G) {i j : I}
    (h : tag K s i = tag K s j) : base K s i = base K s j :=
  congrArg (rep s K) (Subtype.ext h)

def coord (K : AddSubgroup G) (s : I → G) (i : I) : K :=
  ⟨s i - s (base K s i),QuotientAddGroup.eq_iff_sub_mem.mp (tag_base K s i).symm⟩

def bit (K : AddSubgroup G) (s : I → G) (i k : I) : ZMod 2 :=
  if tag K s i = tag K s k then 1 else 0

theorem bit_agree (K : AddSubgroup G) (s : I → G) {i j : I}
    (h : tag K s i = tag K s j) : bit K s i = bit K s j := by
  funext k; simp [bit,h]

theorem bit_detect (K : AddSubgroup G) (s : I → G) {i j : I}
    (h : bit K s i = bit K s j) : tag K s i = tag K s j := by
  by_contra e
  have z := congrFun h j
  simp [bit,e] at z

structure Side (I G H : Type*) [AddCommGroup G] [AddCommGroup H] where
  row : I → G
  K : AddSubgroup G
  L : AddSubgroup G
  offset : G
  inL : ∀ i, row i + row i - offset ∈ L
  rowMap : K →+ H
  rowInj : Injective rowMap
  issueMap : L →+ H
  agree : ∀ (k : K) (l : L), (l:G) = (k:G)+(k:G) → issueMap l = rowMap k + rowMap k

def issued (S : Side I G H) (i : I) : S.L :=
  ⟨S.row i + S.row i - S.offset, S.inL i⟩

def model (S : Side I G H) (C : Cover H Ω) (i : I) : Ω × (I → ZMod 2) :=
  (C.half (S.issueMap (issued S (base S.K S.row i))) +
       C.e (S.rowMap (coord S.K S.row i)),bit S.K S.row i)

theorem model_double (S : Side I G H) (C : Cover H Ω) (i:I) :
    model S C i + model S C i = (C.e (S.issueMap (issued S i)),0) := by
  let j := base S.K S.row i
  let x := coord S.K S.row i
  have eh : S.issueMap (issued S i - issued S j) = S.rowMap x + S.rowMap x := by
    apply S.agree
    change (S.row i+S.row i-S.offset)-(S.row j+S.row j-S.offset) =
      (S.row i-S.row j)+(S.row i-S.row j)
    abel
  have eq : S.issueMap (issued S i) =
      S.issueMap (issued S j)+(S.rowMap x+S.rowMap x) := by
    rw [←eh,map_sub]
    abel
  apply Prod.ext
  · change (C.half (S.issueMap (issued S j))+C.e (S.rowMap x))+
        (C.half (S.issueMap (issued S j))+C.e (S.rowMap x)) = _
    calc _ = (C.half (S.issueMap (issued S j))+C.half (S.issueMap (issued S j)))+
              (C.e (S.rowMap x)+C.e (S.rowMap x)) := by abel
         _ = _ := by rw [C.double_half,eq,map_add,map_add]
  · funext k
    change bit S.K S.row i k + bit S.K S.row i k = 0
    by_cases h : tag S.K S.row i = tag S.K S.row k <;> simp [bit,h] <;> decide

theorem model_injective (S : Side I G H) (C : Cover H Ω) (hr : Injective S.row) :
    Injective (model S C) := by
  intro i j h
  have ht := bit_detect S.K S.row (congrArg Prod.snd h)
  have he := same_base S.K S.row ht
  have h₁ := congrArg Prod.fst h
  change C.half (S.issueMap (issued S (base S.K S.row i)))+C.e (S.rowMap (coord S.K S.row i)) =
    C.half (S.issueMap (issued S (base S.K S.row j)))+C.e (S.rowMap (coord S.K S.row j)) at h₁
  rw [he] at h₁
  have ec := congrArg Subtype.val (S.rowInj (C.inj (add_left_cancel h₁)))
  change S.row i - S.row (base S.K S.row i) = S.row j - S.row (base S.K S.row j) at ec
  rw [he] at ec
  exact hr (sub_left_inj.mp ec)

/-- Reflection of a *real* collision into the model. The shifts are represented
in exactly the group of row coordinates, without requiring all rows to lie there. -/
theorem reflect_forward (S : Side I G H) (C : Cover H Ω)
    {i j : I} {u v : S.K} (h : S.row i+(u:G) = S.row j+(v:G)) :
    model S C i + (C.e (S.rowMap u),0) = model S C j + (C.e (S.rowMap v),0) := by
  have et : tag S.K S.row i = tag S.K S.row j := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [show S.row i-S.row j=(v:G)-(u:G) from
      sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h)]
    exact S.K.sub_mem v.property u.property
  have same := same_base S.K S.row et
  have e : coord S.K S.row i + u = coord S.K S.row j + v := by
    apply Subtype.ext
    change (S.row i-S.row (base S.K S.row i))+(u:G)=(S.row j-S.row (base S.K S.row j))+(v:G)
    rw [same]
    calc _ = (S.row i+(u:G))-S.row (base S.K S.row j) := by abel
         _ = _ := by rw [h]; abel
  apply Prod.ext
  · change (C.half _ + C.e (S.rowMap (coord S.K S.row i)))+C.e (S.rowMap u) =
       (C.half _ + C.e (S.rowMap (coord S.K S.row j)))+C.e (S.rowMap v)
    simp only [same,add_assoc,←map_add,e]
  · simpa [model] using bit_agree S.K S.row et

#print axioms model_double
#print axioms model_injective
#print axioms reflect_forward
end
end Sun34.PaperC.Transfer
