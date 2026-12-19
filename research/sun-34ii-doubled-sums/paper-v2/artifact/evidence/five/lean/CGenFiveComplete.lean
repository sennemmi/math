import CGenF5Level15
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
theorem five_labelled (a b:Fin 5→G) (ha:Function.Injective a) (hb:Function.Injective b) : EitherMatch a b := fromRoot n11332 a b ha hb
theorem five (A B : Finset G) (ha:A.card=5) (hb:B.card=5) : SetMatch A B := recoverSets five_labelled A B ha hb
#print axioms five_labelled
#print axioms five
end Sun34.PaperC.Five
