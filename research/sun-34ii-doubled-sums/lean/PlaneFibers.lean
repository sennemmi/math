import ElementaryFour
import F2Coordinates

/-! Three possible shift values always lie in an affine binary plane. Pair
slots are redistributed into the row fibers of that plane; one member of
a complete input pair is never used twice. This works for every row table,
including the two possible five-row distributions, without inspecting them. -/
namespace Sun34.Elementary
open Function Finset Pairs Geometry
noncomputable section
open scoped Classical

private def slots {n:ℕ} : Fin (n/2)×Fin 2 ↪ Fin n where
  toFun z:=pos z.1 z.2
  inj':=by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have eq:2*i.val+a.val=2*j.val+b.val:=congrArg Fin.val e
    have ha:=a.isLt; have hb:=b.isLt
    have ij:i.val=j.val:=by omega
    have ab:a.val=b.val:=by omega
    exact Prod.ext (Fin.ext ij) (Fin.ext ab)

private theorem movePairs {n:ℕ}{K J:Type*}[Fintype K]
    (s:Fin n→K) (t:Fin n→J) (hp:∀ j:Fin (n/2),t (pos j 0)=t (pos j 1)) :
    ∃ π:Equiv.Perm (Fin n), ∀ z:PairIx s,t (π (slot s (z,0)))=t (π (slot s (z,1))) := by
  have cs:=Fintype.card_le_of_injective (slot s) (slot s).injective
  have l : Fintype.card (PairIx s)≤Fintype.card (Fin (n/2)) := by
    simp only [Fintype.card_prod,Fintype.card_fin] at cs ⊢; omega
  obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le l
  let e:PairIx s×Fin 2 ↪Fin n:=(f.prodMap (Function.Embedding.refl _)).trans slots
  obtain ⟨π,hπ⟩:=extend_embeddings (slot s) e
  exact ⟨π,fun z=>by rw [hπ,hπ]; exact hp (f z)⟩

theorem affinePlane {n:ℕ} (e:E≃+V×ZMod 2) (x t:Fin n→E) (hx:Injective x)
    (hp:∀ j:Fin (n/2),t (pos j 0)=t (pos j 1)) (z:ZMod 2) (plane:∀i,(e (t i)).2=z) :
    RowMatch x t := by
  let s (i:Fin n):ZMod 2:=(e (x i)).2
  obtain ⟨π,pairs⟩:=movePairs s t hp
  let h (i j:Fin n):=x i+t (π j)
  have cross (i k p q:Fin n) (eq:h i p=h k q) : s i=s k := by
    apply add_right_cancel (b:=z)
    have eq':=congrArg (fun v:E=>(e v).2) eq
    simpa only [h,map_add,Prod.snd_add,plane,s] using eq'
  obtain ⟨τ,good⟩:=glue s h cross (by
    intro j
    let b:=enum s j
    let r (i:Fin (cap s j)):V:=(e (x (b i))).1
    let w (i:Fin (cap s j)):V:=(e (t (π (b i)))).1
    have hr:Injective r := by
      intro a c eq
      apply b.injective; apply Subtype.ext; apply hx; apply e.injective
      exact Prod.ext eq ((b a).property.trans (b c).property.symm)
    have sz:=Fintype.card_le_of_injective r hr
    have size4 : cap s j ≤ 4 := by simpa using sz
    have pp (i:Fin ((cap s j)/2)):w (pos i 0)=w (pos i 1) :=
      congrArg (fun v:E=>(e v).1) (pairs ⟨j,i⟩)
    obtain ⟨σ,hσ⟩:=upToFour (by decide +kernel : ∀v:V,v+v=0) size4 r w hr pp
    refine ⟨b.symm.trans (σ.trans b),?_⟩
    intro i k eq
    obtain ⟨i,rfl⟩:=b.surjective i
    obtain ⟨k,rfl⟩:=b.surjective k
    apply congrArg b; apply hσ
    have eq':=congrArg (fun p:E=>(e p).1) eq
    simpa [h,r,w,map_add] using eq')
  exact ⟨τ.trans π,good⟩

theorem five (x t:Fin 5→E) (hx:Injective x)
    (hp:∀j:Fin (5/2),t (pos j 0)=t (pos j 1)) : RowMatch x t := by
  obtain ⟨d,hd,h0,h2⟩:=normal_of_two (t 0-t 4) (t 2-t 4)
  let e:=coord true d hd
  have equal (i:Fin 5) (h:dot d (t i-t 4)=0): (e (t i)).2=(e (t 4)).2 := by
    apply sub_eq_zero.mp
    simpa only [←plane_normal _ _ hd,map_sub,Prod.snd_sub,e] using h
  have h01:t 0=t 1:=hp 0
  have h23:t 2=t 3:=hp 1
  apply affinePlane e x t hx hp (e (t 4)).2
  intro i; fin_cases i
  · exact equal 0 h0
  · change (e (t 1)).2=(e (t 4)).2; rw [←h01]; exact equal 0 h0
  · exact equal 2 h2
  · change (e (t 3)).2=(e (t 4)).2; rw [←h23]; exact equal 2 h2
  · rfl
#print axioms affinePlane
#print axioms five
end
end Sun34.Elementary
