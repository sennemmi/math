import PlaneTriple
import F2Coordinates
import PairAllocation

/-! Six/eight rows are unions of entire affine lines. Matching mod the
missing line (six) or the sum of the four tags (eight) handles all inputs. -/
namespace Sun34.Elementary
open Function Finset Geometry Pairs

private def row0 {k:ℕ} (j:Fin k):Fin (k*2):=⟨2*j.val,by have hj:=j.isLt; omega⟩
private def splitEven {k:ℕ}:Fin (k*2) ↪Fin k×ZMod 2 where
  toFun i:=(⟨i.val/2,by have hi:=i.isLt;omega⟩,⟨i.val%2,Nat.mod_lt _ (by decide)⟩)
  inj':=by
    intro i j h
    have d:i.val/2=j.val/2:=congrArg (fun z:Fin k×ZMod 2=>z.1.val) h
    have r:i.val%2=j.val%2:=congrArg (fun z:Fin k×ZMod 2=>z.2.val) h
    exact Fin.ext (by omega)

theorem evenLift {k:ℕ} (e:E≃+V×ZMod 2) (t:Fin (k*2)→E)
    (hp:∀ j:Fin ((k*2)/2),t (pos j 0)=t (pos j 1))
    {S:Set V} (h:Fits S (fun j=>(e (t (row0 (k:=k) j))).1)) :
    Fits {x:E|(e x).1∈S} t := by
  have g:=((Fits.double e (fun j=>t (row0 (k:=k) j)) h).mapIndex splitEven)
  have eq:(fun i:Fin (k*2)=>t (row0 ((splitEven i).1)))=t := by
    funext i
    let j:Fin ((k*2)/2):=⟨i.val/2,by have hi:=i.isLt;omega⟩
    have first : row0 (splitEven i).1=pos j 0 := Fin.ext (by change 2*(i.val/2)=2*(i.val/2)+0; omega)
    rw [first]; by_cases eq:i.val%2=0
    · exact congrArg t (Fin.ext (by simp [pos,j] <;> omega))
    · exact (hp j).trans (congrArg t (Fin.ext (by simp [pos,j] <;> omega)))
  change Fits _ (fun i:Fin (k*2)=>t (row0 (splitEven i).1)) at g
  rwa [eq] at g

theorem eight (t:Fin 8→E) (hp:∀j:Fin (8/2),t (pos j 0)=t (pos j 1)):
    Fits Set.univ t := by
  let s:=t 0+t 2+t 4+t 6
  obtain ⟨d,hd,axis⟩ : ∃d:E, ∃hd:d≠0,((coord false d hd) s).1=0 := by
    by_cases h:s=0
    · let u:E:=fun _=>1
      have hu:u≠0:=fun eq=>one_ne_zero (congrFun eq 0)
      exact ⟨u,hu,by rw [h,map_zero]; rfl⟩
    · exact ⟨s,h,quotient_axis s h⟩
  let e:=coord false d hd
  let w (i:Fin 4):V:=(e (t (row0 i))).1
  have hz:w 0+w 1+w 2+w 3=0 := by
    change (e (t 0)).1+(e (t 2)).1+(e (t 4)).1+(e (t 6)).1=0
    simpa only [s,e,map_add,Prod.fst_add] using axis
  exact (evenLift (k:=4) e t hp (quartet w hz)).monotone (Set.subset_univ _)

theorem seven (x t:Fin 7→E) (hx:Injective x)
    (hp:∀j:Fin (7/2),t (pos j 0)=t (pos j 1)) : RowMatch x t := by
  obtain ⟨u,hu⟩:=missingOne x hx (by decide)
  let s:Fin 8→E:=Fin.lastCases (t 6) t
  have pp (j:Fin (8/2)):s (pos j 0)=s (pos j 1) := by
    fin_cases j <;> first | exact hp 0 | exact hp 1 | exact hp 2 | rfl
  apply Fits.toMatch hx; rw [hu]
  have got:=(eight s pp).delete (Fin.last 7) u Fin.castSuccEmb
    (fun i eq=>by have h:=congrArg Fin.val eq;change i.val=7 at h;omega)
  simpa only [Function.comp_def,s,Fin.coe_castSuccEmb,Fin.lastCases_castSucc] using got

theorem six (x t:Fin 6→E) (hx:Injective x)
    (hp:∀j:Fin (6/2),t (pos j 0)=t (pos j 1)) : RowMatch x t := by
  classical
  let A:=univ.image x
  have sz:A.card=6:=by simp [A,card_image_of_injective _ hx]
  have sc:Aᶜ.card=2:=by rw [card_compl,sz] <;> decide
  obtain ⟨u,v,uv,missing⟩:=card_eq_two.mp sc
  let d:=u-v
  have hd:d≠0:=sub_ne_zero.mpr uv
  let e:=coord false d hd
  have qeq : (e u).1=(e v).1 := sub_eq_zero.mp (by
    simpa only [d,map_sub,Prod.fst_sub,e] using quotient_axis d hd)
  let w (j:Fin 3):V:=(e (t (row0 j))).1
  have g:=evenLift (k:=3) e t hp (triple w (e u).1)
  apply Fits.toMatch hx; apply g.monotone
  intro z nz
  by_contra miss
  have m:z∈Aᶜ:=by simpa [A,Set.mem_range] using miss
  rw [missing,mem_insert,mem_singleton] at m
  exact nz (m.elim (fun eq=>by rw [eq]) (fun eq=>by rw [eq,qeq]))
#print axioms six
#print axioms seven
#print axioms eight
end Sun34.Elementary
