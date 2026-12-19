import FourModel

namespace Sun34.Four
def perm0123 : Equiv.Perm (Fin 4) :=
  ⟨![0,1,2,3], ![0,1,2,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm0132 : Equiv.Perm (Fin 4) :=
  ⟨![0,1,3,2], ![0,1,3,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm0213 : Equiv.Perm (Fin 4) :=
  ⟨![0,2,1,3], ![0,2,1,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm0231 : Equiv.Perm (Fin 4) :=
  ⟨![0,2,3,1], ![0,3,1,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm0312 : Equiv.Perm (Fin 4) :=
  ⟨![0,3,1,2], ![0,2,3,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm0321 : Equiv.Perm (Fin 4) :=
  ⟨![0,3,2,1], ![0,3,2,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm1023 : Equiv.Perm (Fin 4) :=
  ⟨![1,0,2,3], ![1,0,2,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm1032 : Equiv.Perm (Fin 4) :=
  ⟨![1,0,3,2], ![1,0,3,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm1203 : Equiv.Perm (Fin 4) :=
  ⟨![1,2,0,3], ![2,0,1,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm1230 : Equiv.Perm (Fin 4) :=
  ⟨![1,2,3,0], ![3,0,1,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm1302 : Equiv.Perm (Fin 4) :=
  ⟨![1,3,0,2], ![2,0,3,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm1320 : Equiv.Perm (Fin 4) :=
  ⟨![1,3,2,0], ![3,0,2,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm2013 : Equiv.Perm (Fin 4) :=
  ⟨![2,0,1,3], ![1,2,0,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm2031 : Equiv.Perm (Fin 4) :=
  ⟨![2,0,3,1], ![1,3,0,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm2103 : Equiv.Perm (Fin 4) :=
  ⟨![2,1,0,3], ![2,1,0,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm2130 : Equiv.Perm (Fin 4) :=
  ⟨![2,1,3,0], ![3,1,0,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm2301 : Equiv.Perm (Fin 4) :=
  ⟨![2,3,0,1], ![2,3,0,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm2310 : Equiv.Perm (Fin 4) :=
  ⟨![2,3,1,0], ![3,2,0,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm3012 : Equiv.Perm (Fin 4) :=
  ⟨![3,0,1,2], ![1,2,3,0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm3021 : Equiv.Perm (Fin 4) :=
  ⟨![3,0,2,1], ![1,3,2,0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm3102 : Equiv.Perm (Fin 4) :=
  ⟨![3,1,0,2], ![2,1,3,0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def perm3120 : Equiv.Perm (Fin 4) :=
  ⟨![3,1,2,0], ![3,1,2,0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

end Sun34.Four
