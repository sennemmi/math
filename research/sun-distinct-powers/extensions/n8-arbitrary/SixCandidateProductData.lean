import SixCandidateResidueGuard
namespace SunDistinctPowers.EightLocal
def sixProductData : List ℕ := [1, 2, 3, 4, 5, 6, 8, 10, 12, 9, 15, 18, 16, 20, 24, 25, 30, 36, 32, 40, 48, 50, 60, 72, 27, 45, 54, 75, 90, 108, 64, 80, 96, 100, 120, 144, 125, 150, 180, 216, 128, 160, 192, 200, 240, 288, 250, 300, 360, 432, 81, 135, 162, 225, 270, 324, 375, 450, 540, 648, 256, 320, 384, 400, 480, 576, 500, 600, 720, 864, 625, 750, 900, 1080, 1296]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem sixProductData_eq : weightProductsList 6 4 = sixProductData := by decide +kernel
#print axioms sixProductData_eq
end SunDistinctPowers.EightLocal
