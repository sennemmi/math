import FourL08B00

namespace Sun34
universe u
theorem four_labelled {G : Type u} [AddCommGroup G] (a b : Fin 4 → G)
    (ha : Function.Injective a) (hb : Function.Injective b) : EitherMatch a b :=
  Four.fromRoot Four.node0 a b ha hb

theorem four {G : Type u} [AddCommGroup G] (A B : Finset G) (hA : A.card = 4) (hB : B.card = 4) :
    SetMatch A B := recoverSets four_labelled A B hA hB

#print axioms four
end Sun34
