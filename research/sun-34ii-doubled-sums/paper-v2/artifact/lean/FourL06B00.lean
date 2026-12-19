import FourL00B02
import FourL00B03
import FourL00B05
import FourL00B08
import FourL00B09
import FourL00B12
import FourL00B13
import FourL03B01
import FourL04B00
import FourL05B00

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node1 : DAG.Cert u v [(1,0,0,0,2,0),(0,0,0,2,-2,0)] := by
  apply DAG.Cert.branch _ false perm0312
  apply six
  · exact .castRows _ [[-1,0,0],[1,1,1],[1,1,0]] (by decide) node2
  · exact .castRows _ [[0,1,0],[-1,0,-1],[0,0,1]] (by decide) node87
  · exact .castRows _ [[0,1,0],[-1,0,0],[0,0,1]] (by decide) node88
  · exact .castRows _ [[0,1,0],[-1,1,-1],[0,0,1]] (by decide) node89
  · exact .castRows _ [[0,1,0],[-1,1,0],[0,0,1]] (by decide) node168
  · exact .castRows _ [[0,1,0],[1,0,-1],[0,0,1]] (by decide) node240

theorem node242 : DAG.Cert u v [(1,0,0,2,0,0),(0,0,1,0,0,2)] := by
  apply DAG.Cert.branch _ false perm0321
  apply six
  · exact .castRows _ [[-1,0,0],[0,0,1],[1,1,0]] (by decide) node243
  · exact .castRows _ [[0,1,0],[-1,0,0],[0,0,1]] (by decide) node244
  · exact .castRows _ [[1,1,1],[0,0,1],[-1,0,-1]] (by decide) node243
  · exact .castRows _ [[0,1,0],[-1,1,0],[0,0,1]] (by decide) node290
  · exact .castRows _ [[0,1,0],[0,0,1],[-1,1,-1]] (by decide) node323
  · exact .castRows _ [[0,1,0],[1,0,1],[0,0,1]] (by decide) node361

theorem node383 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,4,-2,0)] := by
  apply DAG.Cert.branch _ false perm0231
  apply six
  · exact .castRows _ [[-1,0,0],[-2,-2,1],[1,1,0]] (by decide) node87
  · exact .castRows _ [[0,1,0],[-1,0,0],[1,0,1]] (by decide) node384
  · exact .castRows _ [[0,1,0],[0,0,1],[-1,0,0]] (by decide) node423
  · exact .castRows _ [[-1,2,-1],[-2,2,-1],[1,-1,1]] (by decide) node424
  · exact .castRows _ [[0,1,0],[0,0,1],[-1,1,0]] (by decide) node470
  · exact .castRows _ [[0,1,0],[0,0,1],[-1,0,1]] (by decide) node471

theorem node617 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,-2,4),(0,0,1,2,-2,2)] := by
  apply DAG.Cert.branch _ false perm0321
  apply six
  · exact .castRows _ [[-1,0,0,0],[0,0,1,0],[-1,-1,0,1],[1,1,0,0]] (by decide) node453
  · exact .castRows _ [[0,1,0,0],[-1,0,0,0],[-1,0,-1,1],[-1,0,-1,0]] (by decide) node618
  · exact .castRows _ [[0,1,0,0],[-1,0,1,-1],[-1,0,0,0],[-1,0,0,-1]] (by decide) node630
  · exact .castRows _ [[1,0,1,0],[0,0,1,0],[1,-1,1,1],[-1,1,-1,0]] (by decide) node631
  · exact .castRows _ [[1,0,0,1],[0,0,1,0],[1,-1,0,2],[-1,1,0,-1]] (by decide) node647
  · exact .castRows _ [[0,1,0,0],[1,0,0,1],[1,0,-1,2],[1,0,-1,1]] (by decide) node630

theorem node651 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,2,-2),(0,0,1,0,2,0)] := by
  apply DAG.Cert.branch _ false perm0231
  apply six
  · exact .castRows _ [[-1,0,0,0],[-1,-1,1,0],[0,0,0,1],[1,1,0,0]] (by decide) node167
  · exact .castRows _ [[-1,1,-1,0],[-1,0,0,0],[0,0,0,1],[1,0,1,0]] (by decide) node652
  · exact .castRows _ [[1,1,0,1],[1,0,1,1],[0,0,0,1],[-1,0,0,-1]] (by decide) node167
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,-1,1,0]] (by decide) node662
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,1,0,-1]] (by decide) node679
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,1,-1]] (by decide) node691

theorem node700 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,4,2,-4),(0,0,1,2,2,-2)] := by
  apply DAG.Cert.branch _ false perm0321
  apply six
  · exact .castRows _ [[-1,0,0,0],[-2,-2,1,0],[-1,-1,0,1],[1,1,0,0]] (by decide) node701
  · exact .castRows _ [[0,1,0,0],[-1,0,0,0],[0,0,0,1],[1,0,1,0]] (by decide) node702
  · exact .castRows _ [[0,1,0,0],[-1,0,1,-1],[-1,0,0,0],[1,0,0,1]] (by decide) node711
  · exact .castRows _ [[-1,2,-1,0],[-2,2,-1,0],[-1,1,-1,1],[1,-1,1,0]] (by decide) node701
  · exact .castRows _ [[1,0,0,1],[2,-2,1,2],[1,-1,0,2],[-1,1,0,-1]] (by decide) node712
  · exact .castRows _ [[0,1,0,0],[1,0,0,1],[0,0,0,1],[-1,0,1,-1]] (by decide) node717

end Sun34.Four
