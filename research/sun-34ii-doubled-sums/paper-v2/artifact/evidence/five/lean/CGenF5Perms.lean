import CGenFiveModel
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def P0 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,2,3,4]
  invFun := ![0,1,2,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P1 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,2,4,3]
  invFun := ![0,1,2,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P2 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,3,2,4]
  invFun := ![0,1,3,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P3 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,3,4,2]
  invFun := ![0,1,4,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P4 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,4,2,3]
  invFun := ![0,1,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P5 : Equiv.Perm (Fin 5) where
  toFun := ![0,1,4,3,2]
  invFun := ![0,1,4,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P6 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,1,3,4]
  invFun := ![0,2,1,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P7 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,1,4,3]
  invFun := ![0,2,1,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P8 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,3,1,4]
  invFun := ![0,3,1,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P9 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,3,4,1]
  invFun := ![0,4,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P10 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,4,1,3]
  invFun := ![0,3,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P11 : Equiv.Perm (Fin 5) where
  toFun := ![0,2,4,3,1]
  invFun := ![0,4,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P12 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,1,2,4]
  invFun := ![0,2,3,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P13 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,1,4,2]
  invFun := ![0,2,4,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P14 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,2,1,4]
  invFun := ![0,3,2,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P15 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,2,4,1]
  invFun := ![0,4,2,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P16 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,4,1,2]
  invFun := ![0,3,4,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P17 : Equiv.Perm (Fin 5) where
  toFun := ![0,3,4,2,1]
  invFun := ![0,4,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P18 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,1,2,3]
  invFun := ![0,2,3,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P19 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,1,3,2]
  invFun := ![0,2,4,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P20 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,2,1,3]
  invFun := ![0,3,2,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P21 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,2,3,1]
  invFun := ![0,4,2,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P22 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,3,1,2]
  invFun := ![0,3,4,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P23 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,3,2,1]
  invFun := ![0,4,3,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P24 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,2,3,4]
  invFun := ![1,0,2,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P25 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,2,4,3]
  invFun := ![1,0,2,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P26 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,3,2,4]
  invFun := ![1,0,3,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P27 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,3,4,2]
  invFun := ![1,0,4,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P28 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,4,2,3]
  invFun := ![1,0,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P29 : Equiv.Perm (Fin 5) where
  toFun := ![1,0,4,3,2]
  invFun := ![1,0,4,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P30 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,0,3,4]
  invFun := ![2,0,1,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P31 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,0,4,3]
  invFun := ![2,0,1,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P32 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,3,0,4]
  invFun := ![3,0,1,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P33 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,3,4,0]
  invFun := ![4,0,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P34 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,4,0,3]
  invFun := ![3,0,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P35 : Equiv.Perm (Fin 5) where
  toFun := ![1,2,4,3,0]
  invFun := ![4,0,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P36 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,0,2,4]
  invFun := ![2,0,3,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P37 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,0,4,2]
  invFun := ![2,0,4,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P38 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,2,0,4]
  invFun := ![3,0,2,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P39 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,2,4,0]
  invFun := ![4,0,2,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P40 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,4,0,2]
  invFun := ![3,0,4,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P41 : Equiv.Perm (Fin 5) where
  toFun := ![1,3,4,2,0]
  invFun := ![4,0,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P42 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,0,2,3]
  invFun := ![2,0,3,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P43 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,0,3,2]
  invFun := ![2,0,4,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P44 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,2,0,3]
  invFun := ![3,0,2,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P45 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,2,3,0]
  invFun := ![4,0,2,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P46 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,3,0,2]
  invFun := ![3,0,4,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P47 : Equiv.Perm (Fin 5) where
  toFun := ![1,4,3,2,0]
  invFun := ![4,0,3,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P48 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,1,3,4]
  invFun := ![1,2,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P49 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,1,4,3]
  invFun := ![1,2,0,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P50 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,3,1,4]
  invFun := ![1,3,0,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P51 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,3,4,1]
  invFun := ![1,4,0,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P52 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,4,1,3]
  invFun := ![1,3,0,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P53 : Equiv.Perm (Fin 5) where
  toFun := ![2,0,4,3,1]
  invFun := ![1,4,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P54 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,0,3,4]
  invFun := ![2,1,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P55 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,0,4,3]
  invFun := ![2,1,0,4,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P56 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,3,0,4]
  invFun := ![3,1,0,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P57 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,3,4,0]
  invFun := ![4,1,0,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P58 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,4,0,3]
  invFun := ![3,1,0,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P59 : Equiv.Perm (Fin 5) where
  toFun := ![2,1,4,3,0]
  invFun := ![4,1,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P60 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,0,1,4]
  invFun := ![2,3,0,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P61 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,0,4,1]
  invFun := ![2,4,0,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P62 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,1,0,4]
  invFun := ![3,2,0,1,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P63 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,1,4,0]
  invFun := ![4,2,0,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P64 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,4,0,1]
  invFun := ![3,4,0,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P65 : Equiv.Perm (Fin 5) where
  toFun := ![2,3,4,1,0]
  invFun := ![4,3,0,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P66 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,0,1,3]
  invFun := ![2,3,0,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P67 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,0,3,1]
  invFun := ![2,4,0,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P68 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,1,0,3]
  invFun := ![3,2,0,4,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P69 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,1,3,0]
  invFun := ![4,2,0,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P70 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,3,0,1]
  invFun := ![3,4,0,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P71 : Equiv.Perm (Fin 5) where
  toFun := ![2,4,3,1,0]
  invFun := ![4,3,0,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P72 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,1,2,4]
  invFun := ![1,2,3,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P73 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,1,4,2]
  invFun := ![1,2,4,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P74 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,2,1,4]
  invFun := ![1,3,2,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P75 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,2,4,1]
  invFun := ![1,4,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P76 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,4,1,2]
  invFun := ![1,3,4,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P77 : Equiv.Perm (Fin 5) where
  toFun := ![3,0,4,2,1]
  invFun := ![1,4,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P78 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,0,2,4]
  invFun := ![2,1,3,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P79 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,0,4,2]
  invFun := ![2,1,4,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P80 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,2,0,4]
  invFun := ![3,1,2,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P81 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,2,4,0]
  invFun := ![4,1,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P82 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,4,0,2]
  invFun := ![3,1,4,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P83 : Equiv.Perm (Fin 5) where
  toFun := ![3,1,4,2,0]
  invFun := ![4,1,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P84 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,0,1,4]
  invFun := ![2,3,1,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P85 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,0,4,1]
  invFun := ![2,4,1,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P86 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,1,0,4]
  invFun := ![3,2,1,0,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P87 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,1,4,0]
  invFun := ![4,2,1,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P88 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,4,0,1]
  invFun := ![3,4,1,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P89 : Equiv.Perm (Fin 5) where
  toFun := ![3,2,4,1,0]
  invFun := ![4,3,1,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P90 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,0,1,2]
  invFun := ![2,3,4,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P91 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,0,2,1]
  invFun := ![2,4,3,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P92 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,1,0,2]
  invFun := ![3,2,4,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P93 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,1,2,0]
  invFun := ![4,2,3,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P94 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,2,0,1]
  invFun := ![3,4,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P95 : Equiv.Perm (Fin 5) where
  toFun := ![3,4,2,1,0]
  invFun := ![4,3,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P96 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,1,2,3]
  invFun := ![1,2,3,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P97 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,1,3,2]
  invFun := ![1,2,4,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P98 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,2,1,3]
  invFun := ![1,3,2,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P99 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,2,3,1]
  invFun := ![1,4,2,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P100 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,3,1,2]
  invFun := ![1,3,4,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P101 : Equiv.Perm (Fin 5) where
  toFun := ![4,0,3,2,1]
  invFun := ![1,4,3,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P102 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,0,2,3]
  invFun := ![2,1,3,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P103 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,0,3,2]
  invFun := ![2,1,4,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P104 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,2,0,3]
  invFun := ![3,1,2,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P105 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,2,3,0]
  invFun := ![4,1,2,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P106 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,3,0,2]
  invFun := ![3,1,4,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P107 : Equiv.Perm (Fin 5) where
  toFun := ![4,1,3,2,0]
  invFun := ![4,1,3,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P108 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,0,1,3]
  invFun := ![2,3,1,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P109 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,0,3,1]
  invFun := ![2,4,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P110 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,1,0,3]
  invFun := ![3,2,1,4,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P111 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,1,3,0]
  invFun := ![4,2,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P112 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,3,0,1]
  invFun := ![3,4,1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P113 : Equiv.Perm (Fin 5) where
  toFun := ![4,2,3,1,0]
  invFun := ![4,3,1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P114 : Equiv.Perm (Fin 5) where
  toFun := ![4,3,0,1,2]
  invFun := ![2,3,4,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P116 : Equiv.Perm (Fin 5) where
  toFun := ![4,3,1,0,2]
  invFun := ![3,2,4,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P117 : Equiv.Perm (Fin 5) where
  toFun := ![4,3,1,2,0]
  invFun := ![4,2,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P118 : Equiv.Perm (Fin 5) where
  toFun := ![4,3,2,0,1]
  invFun := ![3,4,2,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def P119 : Equiv.Perm (Fin 5) where
  toFun := ![4,3,2,1,0]
  invFun := ![4,3,2,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
private theorem pr1_internal : ∀ x∈required, move P1 x∈required ∨ -(move P1 x)∈required := by
  intro x h
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem pr1 : ∀ x∈required, move P1 x∈required ∨ -(move P1 x)∈required := pr1_internal
private theorem pr2_internal : ∀ x∈required, move P2 x∈required ∨ -(move P2 x)∈required := by
  intro x h
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem pr2 : ∀ x∈required, move P2 x∈required ∨ -(move P2 x)∈required := pr2_internal
private theorem pr3_internal : ∀ x∈required, move P3 x∈required ∨ -(move P3 x)∈required := by
  intro x h
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem pr3 : ∀ x∈required, move P3 x∈required ∨ -(move P3 x)∈required := pr3_internal
private theorem pr4_internal : ∀ x∈required, move P4 x∈required ∨ -(move P4 x)∈required := by
  intro x h
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem pr4 : ∀ x∈required, move P4 x∈required ∨ -(move P4 x)∈required := pr4_internal
private theorem pr5_internal : ∀ x∈required, move P5 x∈required ∨ -(move P5 x)∈required := by
  intro x h
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem pr5 : ∀ x∈required, move P5 x∈required ∨ -(move P5 x)∈required := pr5_internal
private theorem pr24_internal : ∀ x∈required, move P24 x∈required ∨ -(move P24 x)∈required := by
  intro x h
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem pr24 : ∀ x∈required, move P24 x∈required ∨ -(move P24 x)∈required := pr24_internal
private theorem pr25_internal : ∀ x∈required, move P25 x∈required ∨ -(move P25 x)∈required := by
  intro x h
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem pr25 : ∀ x∈required, move P25 x∈required ∨ -(move P25 x)∈required := pr25_internal
private theorem pr26_internal : ∀ x∈required, move P26 x∈required ∨ -(move P26 x)∈required := by
  intro x h
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem pr26 : ∀ x∈required, move P26 x∈required ∨ -(move P26 x)∈required := pr26_internal
private theorem pr27_internal : ∀ x∈required, move P27 x∈required ∨ -(move P27 x)∈required := by
  intro x h
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem pr27 : ∀ x∈required, move P27 x∈required ∨ -(move P27 x)∈required := pr27_internal
private theorem pr28_internal : ∀ x∈required, move P28 x∈required ∨ -(move P28 x)∈required := by
  intro x h
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem pr28 : ∀ x∈required, move P28 x∈required ∨ -(move P28 x)∈required := pr28_internal
private theorem pr29_internal : ∀ x∈required, move P29 x∈required ∨ -(move P29 x)∈required := by
  intro x h
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem pr29 : ∀ x∈required, move P29 x∈required ∨ -(move P29 x)∈required := pr29_internal
end Sun34.PaperC.Five
