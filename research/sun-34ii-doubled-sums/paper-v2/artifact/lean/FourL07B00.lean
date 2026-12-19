import FourL00B11
import FourL00B12
import FourL00B13
import FourL05B00
import FourL06B00

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node514 : DAG.Cert u v [(1,0,0,2,0,0),(0,0,1,2,-2,2)] := by
  apply DAG.Cert.branch _ false perm0231
  apply six
  · exact .castRows _ [[-1,0,0],[-1,-1,1],[1,1,0]] (by decide) node515
  · exact .castRows _ [[0,1,0],[-1,0,0],[0,0,1]] (by decide) node517
  · exact .castRows _ [[0,1,0],[-1,0,0],[-1,0,-1]] (by decide) node569
  · exact .castRows _ [[0,1,0],[-1,1,0],[0,0,1]] (by decide) node570
  · exact .castRows _ [[1,0,1],[1,-1,2],[-1,1,-1]] (by decide) node571
  · exact .castRows _ [[0,1,0],[1,0,1],[0,0,1]] (by decide) node617

theorem node648 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,-1,2,0,-2)] := by
  apply DAG.Cert.branch _ false perm0312
  apply six
  · exact .castRows _ [[-1,0,0],[-1,-1,1],[1,1,0]] (by decide) node649
  · exact .castRows _ [[0,1,0],[-1,0,0],[-1,0,-1]] (by decide) node650
  · exact .castRows _ [[0,1,0],[-1,0,1],[-1,0,0]] (by decide) node651
  · exact .castRows _ [[0,1,0],[-1,1,0],[-1,1,-1]] (by decide) node699
  · exact .castRows _ [[0,1,0],[-1,1,1],[-1,1,0]] (by decide) node700
  · exact .castRows _ [[0,1,0],[0,0,1],[-1,0,1]] (by decide) node723

end Sun34.Four
