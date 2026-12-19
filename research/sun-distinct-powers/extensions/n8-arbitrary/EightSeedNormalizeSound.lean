import EightProductWalkBridge

namespace SunDistinctPowers.EightLocal.SeedChecker
open SimpleGraph

theorem normalizing_step {m d : ℕ} (hd : 1 < d) (hm : m < d.minFac)
    (y z : (ZMod d)ˣ) (i j : Fin m)
    (h : (weight i : ZMod d) * (y : ZMod d) = (weight j : ZMod d) * (z : ZMod d)) :
    ((y : ZMod d).val * weight i *
       ((List.range m).map (fun w => inverse d (w+1)))[weight j-1]!) % d =
      (z : ZMod d).val := by
  letI : NeZero d := ⟨by omega⟩
  have he : ((List.range m).map (fun w => inverse d (w+1)))[weight j-1]! =
      inverse d (weight j) := by
    have hj : weight j-1=j.val := by simp [weight]
    rw [hj,getElem!_pos]
    · simp [weight]
    · simp [j.isLt]
  rw [he]
  have hj : Nat.Coprime (weight j) d := by
    exact (Nat.coprime_of_lt_minFac (by unfold weight; omega)
      (by unfold weight; have := j.isLt; omega)).symm
  let U := ZMod.unitOfCoprime (weight j) hj
  have hu : (U : ZMod d) = (weight j : ZMod d) := ZMod.coe_unitOfCoprime _ _
  have hh : (weight i : ZMod d) * (y : ZMod d) =
      (weight j : ZMod d) * (z : ZMod d) := by
    simpa [residueCell] using h
  have hz : (((y : ZMod d).val * weight i * inverse d (weight j) : ℕ) : ZMod d) =
      (z : ZMod d) := by
    rw [Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm (y : ZMod d),
      hh,cast_inverse hd hj,← hu]
    calc
      (U : ZMod d) * (z : ZMod d) * ((U⁻¹ : (ZMod d)ˣ) : ZMod d) =
        (z : ZMod d) * ((U : ZMod d) * ((U⁻¹ : (ZMod d)ˣ) : ZMod d)) := by ac_rfl
      _ = _ := by rw [← Units.val_mul]; simp
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hz

theorem scan_walk_support {m d : ℕ} {G : SimpleGraph (Fin m)}
    (hd : 1 < d) (hm : m < d.minFac) (I J : Fin m → Fin m → Fin m)
    (x : Fin m → (ZMod d)ˣ)
    (h : ∀ a b, G.Adj a b → residueCell x (I a b) a = residueCell x (J a b) b)
    {u v : Fin m} (p : G.Walk u v) :
    (walkRowPairs I J p).scanl (fun a e =>
      (a*e.1*((List.range m).map (fun w => inverse d (w+1)))[e.2-1]!)%d)
      ((x u : (ZMod d)ˣ) : ZMod d).val =
      p.support.map (fun t => ((x t : (ZMod d)ˣ) : ZMod d).val) := by
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    have he := normalizing_step hd hm (x a) (x b) (I a b) (J a b)
      (by simpa [residueCell,weight] using h a b hab)
    simp only [walkRowPairs,List.scanl_cons,Walk.support_cons,List.map_cons]
    rw [he,ih]

private theorem zip_maps (l : List (ℕ × ℕ)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a; simp [ih]

theorem normalized_vertices_eq_support {m d : ℕ} {G : SimpleGraph (Fin m)}
    (hd : 1 < d) (hm : m < d.minFac) (I J : Fin m → Fin m → Fin m)
    (x : Fin m → (ZMod d)ˣ)
    (h : ∀ a b, G.Adj a b → residueCell x (I a b) a = residueCell x (J a b) b)
    {u v : Fin m} (p : G.Walk u v) (hx : (x u : ZMod d).val = 1) :
    normalizedVertices m d ((walkRowPairs I J p).map Prod.fst)
      ((walkRowPairs I J p).map Prod.snd) =
        (p.support.map fun t => (x t : ZMod d).val).dropLast := by
  unfold normalizedVertices
  rw [zip_maps]
  simpa only [hx] using congrArg (fun l : List ℕ => l.dropLast) (scan_walk_support hd hm I J x h p)

/-- For canonical column residues an executable ratio image is a
collision exactly when the corresponding rows collide. -/
theorem residueImage_iff {d a b i j : ℕ}
    (hd : 1 < d) (hb : b < d) (hj : Nat.Coprime j d) :
    (a*((i*inverse d j)%d))%d = b ↔ (i*a)%d=(j*b)%d := by
  letI : NeZero d := ⟨by omega⟩
  let U := ZMod.unitOfCoprime j hj
  have hu : (U : ZMod d) = (j : ZMod d) := ZMod.coe_unitOfCoprime _ _
  have hi : (inverse d j : ZMod d) = ((U⁻¹ : (ZMod d)ˣ) : ZMod d) := cast_inverse hd hj
  have hc : (U : ZMod d) * ((U⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
    rw [← Units.val_mul]; simp
  have hc' : ((U⁻¹ : (ZMod d)ˣ) : ZMod d) * (U : ZMod d) = 1 := by
    rw [← Units.val_mul]; simp
  nth_rewrite 1 [← Nat.mod_eq_of_lt hb]
  change (a*((i*inverse d j)%d) ≡ b [MOD d]) ↔ (i*a ≡ j*b [MOD d])
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff]
  simp only [ZMod.natCast_mod,Nat.cast_mul,hi,← hu]
  constructor
  · intro h
    calc
      (i : ZMod d) * (a : ZMod d) =
          (U : ZMod d) * ((a : ZMod d) * ((i : ZMod d) * ((U⁻¹ : (ZMod d)ˣ) : ZMod d))) := by
        calc
          _ = ((U : ZMod d) * ((U⁻¹ : (ZMod d)ˣ) : ZMod d)) * ((i : ZMod d) * (a : ZMod d)) := by rw [hc,one_mul]
          _ = _ := by ac_rfl
      _ = _ := by rw [h]
  · intro h
    calc
      (a : ZMod d) * ((i : ZMod d) * ((U⁻¹ : (ZMod d)ˣ) : ZMod d)) =
          ((U⁻¹ : (ZMod d)ˣ) : ZMod d) * ((i : ZMod d) * (a : ZMod d)) := by ac_rfl
      _ = _ := by rw [h,← mul_assoc,hc',one_mul]

#print axioms residueImage_iff
#print axioms scan_walk_support
#print axioms normalized_vertices_eq_support
end SunDistinctPowers.EightLocal.SeedChecker