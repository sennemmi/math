import CubeCore
namespace Sun34.Cube
example : check 3 0 0=true := by decide +kernel
example : ∀ j : Fin 1,check 3 (0+j.val) (0 >>> (6*j.val))=true := by decide +kernel
end Sun34.Cube