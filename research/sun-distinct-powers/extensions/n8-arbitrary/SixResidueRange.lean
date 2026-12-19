import SixResidueBlock0
import SixResidueBlock100
import SixResidueBlock200
import SixResidueBlock300
import SixResidueBlock400
import SixResidueBlock500
import SixResidueBlock600
import SixResidueBlock700
import SixResidueBlock800
import SixResidueBlock900
import SixResidueBlock1000
import SixResidueBlock1100
import SixResidueBlock1200

namespace SunDistinctPowers.EightLocal

theorem six_candidate_or_distinct_residues {d : ℕ} (hd : d ≤ 1296)
    (he : eligibleSixModulus d = true) :
    d ∈ sixCompositeCandidates ∨ (sixProductData.map fun a => a%d).Nodup := by
  by_cases h1 : d < 100
  · exact six_residue_block_0 (by omega) h1 he
  by_cases h2 : d < 200
  · exact six_residue_block_100 (by omega) h2 he
  by_cases h3 : d < 300
  · exact six_residue_block_200 (by omega) h3 he
  by_cases h4 : d < 400
  · exact six_residue_block_300 (by omega) h4 he
  by_cases h5 : d < 500
  · exact six_residue_block_400 (by omega) h5 he
  by_cases h6 : d < 600
  · exact six_residue_block_500 (by omega) h6 he
  by_cases h7 : d < 700
  · exact six_residue_block_600 (by omega) h7 he
  by_cases h8 : d < 800
  · exact six_residue_block_700 (by omega) h8 he
  by_cases h9 : d < 900
  · exact six_residue_block_800 (by omega) h9 he
  by_cases h10 : d < 1000
  · exact six_residue_block_900 (by omega) h10 he
  by_cases h11 : d < 1100
  · exact six_residue_block_1000 (by omega) h11 he
  by_cases h12 : d < 1200
  · exact six_residue_block_1100 (by omega) h12 he
  exact six_residue_block_1200 (by omega) (by omega) he
#print axioms six_candidate_or_distinct_residues
end SunDistinctPowers.EightLocal
