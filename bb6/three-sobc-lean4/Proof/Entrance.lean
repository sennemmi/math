import Trace
import Return
namespace BB

private theorem oneFit (n : Nat) (h : 5 ≤ n) : Fit [i] n := by
  refine ⟨⟨[],rfl⟩, ?_⟩
  intro t z p
  have q : Block [i] 12 [i,i] := Block.run 0 .emp (by decide)
  have k := (p.unique q).1
  rw [k, show N [i] = 2 from rfl]
  omega

theorem start59 : ∃ x, Inv x ∧ Entrance .r59 x :=
  ⟨x59, ⟨6,[i],rfl,by decide,oneFit 6 (by decide)⟩, entry59⟩

theorem start348 : ∃ x, Inv x ∧ Entrance .r348 x :=
  ⟨x348, ⟨7,[i],rfl,by decide,oneFit 7 (by decide)⟩, entry348⟩

def u73 : W := [o,i,o,i,o,i,o,i,o,i,o,i,o,i,o,i,o,i,o,i,o,i,i,o,o,i,o,i,o,i,o,o,o]
def b73 : W := [o,o,o,o,o,o,o,o,o,o,i,i,o,o,o,i]

theorem height73 : Sat u73 129024 b73 :=
  (Sat.p0 i (Sat.p0 i (Sat.p0 i (Sat.p0 i (Sat.p0 i (Sat.p0 i (Sat.p0 i (Sat.p0 i (Sat.p0 i (Sat.p0 i (Sat.p0 i (Sat.p1 o (Sat.p0 i (Sat.p0 i (Sat.p0 i (Sat.p0 o Sat.t0))))))))))))))))

theorem fit73 : Fit b73 129023 := by
  refine ⟨⟨[o,o,o,o,o,o,o,o,o,o,i,i,o,o,o],rfl⟩,?_⟩
  intro t z p
  have q := Block.run 10 (Block.run 0 (Block.run 3 Block.emp (by decide)) (by decide)) (by decide)
  have k := (p.unique q).1
  rw [k]
  decide

theorem start73 : ∃ x, Inv x ∧ Entrance .r73 x := by
  refine ⟨X 129023 b73, ⟨129023,b73,rfl,by decide,fit73⟩, ?_⟩
  have e : x73 = X 129023 b73 ∨ Rel .r73 x73 (X 129023 b73) :=
    stepX (Rel .r73) 0 u73 b73 129024 height73
  rcases e with eq | ⟨t,_,r⟩
  · rw [←eq]; exact entry73
  · obtain ⟨n,h⟩ := entry73
    exact ⟨n+t, by rw [run_add,h,r]⟩

end BB

