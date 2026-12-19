import FourL00B05
import FourL06B00
import FourL07B00

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node0 : DAG.Cert u v [(1,0,0,2,0,0)] := by
  apply DAG.Cert.branch _ false perm0213
  apply six
  · exact .castRows _ [[-1,0],[1,1]] (by decide) node1
  · exact .castRows _ [[0,1],[-1,0]] (by decide) node241
  · exact .castRows _ [[0,1],[-1,0]] (by decide) node242
  · exact .castRows _ [[0,1],[-1,1]] (by decide) node383
  · exact .castRows _ [[0,1],[-1,1]] (by decide) node514
  · exact .castRows _ [[0,1],[1,0]] (by decide) node648

end Sun34.Four
