import FourL00B00
import FourL00B02
import FourL00B03
import FourL00B04
import FourL00B05
import FourL00B06
import FourL00B07
import FourL00B08
import FourL00B09
import FourL00B10
import FourL00B11
import FourL00B12
import FourL00B13
import FourL01B03
import FourL02B02
import FourL03B00
import FourL03B01
import FourL04B00

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node2 : DAG.Cert u v [(1,0,0,0,0,2),(0,0,0,2,0,-2),(0,0,0,0,2,-2)] := by
  apply DAG.Cert.branch _ false perm1203
  apply six
  · exact .castRows _ [[-1,0,1,-1],[1,1,0,1],[1,1,-1,2],[1,1,-1,1]] (by decide) node3
  · exact .castRows _ [[0,1,0,0],[-1,0,1,0],[0,0,1,0],[0,0,0,1]] (by decide) node4
  · exact .castRows _ [[0,1,0,0],[-1,0,1,0],[0,0,1,0],[0,0,0,1]] (by decide) node29
  · exact .castRows _ [[0,1,0,0],[-1,1,0,1],[0,0,1,0],[0,0,0,1]] (by decide) node30
  · exact .castRows _ [[0,1,0,0],[-1,1,0,1],[0,0,1,0],[0,0,0,1]] (by decide) node31
  · exact .castRows _ [[0,1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]] (by decide) node32

theorem node89 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,4,-2),(0,0,0,2,-2,0)] := by
  apply DAG.Cert.branch _ false perm1023
  apply six
  · exact .castRows _ [[0,1,0,0],[-1,-1,1,1],[1,1,0,0],[1,1,0,-1]] (by decide) node90
  · exact .castRows _ [[0,1,0,0],[-1,0,0,1],[1,0,1,0],[1,0,1,-1]] (by decide) node110
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,0,0,1],[0,0,0,1]] (by decide) node111
  · exact .castRows _ [[0,1,0,0],[-1,1,0,0],[0,0,0,1],[-1,1,-1,0]] (by decide) node126
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[0,0,0,1]] (by decide) node159
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[0,0,0,1]] (by decide) node167

theorem node168 : DAG.Cert u v [(1,0,0,0,2,0),(0,0,1,0,4,-2),(0,0,0,2,-2,0)] := by
  apply DAG.Cert.branch _ false perm1032
  apply six
  · exact .castRows _ [[0,1,0,0],[-1,-1,1,1],[1,1,0,0],[1,1,0,-1]] (by decide) node169
  · exact .castRows _ [[0,1,0,0],[-1,0,0,1],[0,0,1,0],[0,0,0,1]] (by decide) node182
  · exact .castRows _ [[0,1,0,0],[-1,0,0,1],[1,0,1,0],[1,0,1,-1]] (by decide) node193
  · exact .castRows _ [[0,1,0,0],[-1,1,0,0],[0,0,1,0],[0,0,0,1]] (by decide) node194
  · exact .castRows _ [[0,1,0,0],[-1,1,0,0],[0,0,0,1],[-1,1,-1,0]] (by decide) node202
  · exact .castRows _ [[0,1,0,0],[1,0,1,0],[0,0,1,0],[0,0,0,1]] (by decide) node239

theorem node244 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,2,0),(0,0,1,0,0,2)] := by
  apply DAG.Cert.branch _ false perm1032
  apply six
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,1,0,0]] (by decide) node245
  · exact .castRows _ [[-1,1,-1,0],[0,0,1,0],[0,0,0,1],[1,0,1,0]] (by decide) node260
  · exact .castRows _ [[-1,1,0,-1],[0,0,1,0],[0,0,0,1],[1,0,0,1]] (by decide) node272
  · exact .castRows _ [[1,0,1,0],[0,0,1,0],[0,0,0,1],[-1,1,-1,0]] (by decide) node272
  · exact .castRows _ [[1,0,0,1],[0,0,1,0],[0,0,0,1],[-1,1,0,-1]] (by decide) node260
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,1,-1]] (by decide) node279

theorem node290 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,2,-2),(0,0,1,0,0,2)] := by
  apply DAG.Cert.branch _ false perm0312
  apply six
  · exact .castRows _ [[-1,0,0,0],[-1,-1,1,0],[0,0,0,1],[1,1,0,0]] (by decide) node291
  · exact .castRows _ [[0,1,0,0],[-1,0,0,0],[0,0,0,1],[1,0,1,0]] (by decide) node292
  · exact .castRows _ [[0,1,0,0],[1,0,1,1],[0,0,0,1],[-1,0,0,-1]] (by decide) node292
  · exact .castRows _ [[1,0,1,0],[1,-1,2,0],[0,0,0,1],[-1,1,-1,0]] (by decide) node293
  · exact .castRows _ [[1,0,0,1],[1,-1,1,1],[0,0,0,1],[-1,1,0,-1]] (by decide) node300
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,1,-1]] (by decide) node301

theorem node361 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,-2,2,2),(0,0,1,0,0,2)] := by
  apply DAG.Cert.branch _ false perm0231
  apply six
  · exact .castRows _ [[-1,0,0,0],[1,1,1,0],[0,0,0,1],[1,1,0,0]] (by decide) node362
  · exact .castRows _ [[1,1,1,0],[-1,0,0,0],[0,0,0,1],[-1,0,-1,0]] (by decide) node362
  · exact .castRows _ [[1,1,0,1],[-1,0,1,-1],[0,0,0,1],[-1,0,0,-1]] (by decide) node291
  · exact .castRows _ [[0,1,0,0],[-1,1,0,0],[0,0,0,1],[-1,1,-1,0]] (by decide) node363
  · exact .castRows _ [[0,1,0,0],[-1,1,1,-1],[0,0,0,1],[-1,1,0,-1]] (by decide) node374
  · exact .castRows _ [[0,1,0,0],[1,0,0,1],[0,0,0,1],[-1,0,1,-1]] (by decide) node375

theorem node384 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,0,4,-2,-2)] := by
  apply DAG.Cert.branch _ false perm0312
  apply six
  · exact .castRows _ [[-1,0,0,0],[0,0,1,0],[1,1,0,0],[2,2,0,-1]] (by decide) node385
  · exact .castRows _ [[1,1,1,0],[0,0,1,0],[-1,0,-1,0],[-2,0,-2,-1]] (by decide) node385
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[0,0,0,1]] (by decide) node386
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,1,-1,0],[-1,1,-1,-1]] (by decide) node394
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[0,0,0,1]] (by decide) node411
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,0,1,1],[0,0,0,1]] (by decide) node422

theorem node424 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,-2,4),(0,0,0,2,0,-2)] := by
  apply DAG.Cert.branch _ false perm1203
  apply six
  · exact .castRows _ [[0,1,0,0],[-1,-1,1,1],[0,0,0,1],[-1,-1,0,1]] (by decide) node425
  · exact .castRows _ [[0,1,0,0],[-1,0,0,1],[0,0,0,1],[-1,0,-1,1]] (by decide) node426
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,0,0,1],[0,0,0,1]] (by decide) node451
  · exact .castRows _ [[-1,2,-1,0],[-2,2,-1,0],[1,-1,1,1],[1,-1,1,0]] (by decide) node452
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[0,0,0,1]] (by decide) node453
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[0,0,0,1]] (by decide) node454

theorem node471 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,4,-2,0),(0,0,1,6,-2,-2)] := by
  apply DAG.Cert.branch _ false perm0312
  apply six
  · exact .castRows _ [[-1,0,0,0],[-2,-2,1,0],[-3,-3,0,1],[1,1,0,0]] (by decide) node453
  · exact .castRows _ [[-1,1,-1,0],[-2,0,-1,0],[-3,0,-3,1],[1,0,1,0]] (by decide) node239
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[1,0,0,1]] (by decide) node472
  · exact .castRows _ [[0,1,0,0],[-1,1,0,0],[-1,1,-1,1],[-1,1,-1,0]] (by decide) node483
  · exact .castRows _ [[0,1,0,0],[-1,1,1,-1],[-1,1,0,0],[1,-1,0,1]] (by decide) node495
  · exact .castRows _ [[0,1,0,0],[-1,0,2,-1],[-1,0,1,0],[1,0,-1,1]] (by decide) node422

theorem node515 : DAG.Cert u v [(1,0,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,-2,0)] := by
  apply DAG.Cert.branch _ false perm0312
  apply six
  · exact .castRows _ [[-1,0,0,0],[0,0,1,0],[1,1,0,1],[1,1,0,0]] (by decide) node31
  · exact .castRows _ [[0,1,0,0],[-1,0,0,-1],[0,0,1,0],[0,0,0,1]] (by decide) node516
  · exact .castRows _ [[1,1,1,0],[0,0,1,0],[-1,0,-1,1],[-1,0,-1,0]] (by decide) node31
  · exact .castRows _ [[0,1,0,0],[-1,1,0,-1],[0,0,1,0],[0,0,0,1]] (by decide) node293
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,1,-1,1],[-1,1,-1,0]] (by decide) node324
  · exact .castRows _ [[0,1,0,0],[1,0,1,-1],[0,0,1,0],[0,0,0,1]] (by decide) node362

theorem node517 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,2,-2,2)] := by
  apply DAG.Cert.branch _ false perm0312
  apply six
  · exact .castRows _ [[-1,0,0,0],[0,0,1,0],[-1,-1,0,1],[1,1,0,0]] (by decide) node518
  · exact .castRows _ [[1,1,1,0],[0,0,1,0],[1,0,1,1],[-1,0,-1,0]] (by decide) node518
  · exact .castRows _ [[-1,1,0,-1],[0,0,1,0],[-1,0,0,0],[1,0,0,1]] (by decide) node519
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,1,-1,0]] (by decide) node530
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[-1,1,0,-1]] (by decide) node548
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,0,-1,1]] (by decide) node560

theorem node571 : DAG.Cert u v [(1,0,0,0,0,2),(0,0,1,0,-2,4),(0,0,0,2,0,-2)] := by
  apply DAG.Cert.branch _ false perm1230
  apply six
  · exact .castRows _ [[0,1,0,0],[-1,-1,1,1],[0,0,0,1],[-1,-1,0,1]] (by decide) node572
  · exact .castRows _ [[0,1,0,0],[-1,0,0,1],[0,0,1,0],[0,0,0,1]] (by decide) node573
  · exact .castRows _ [[0,1,0,0],[-1,0,0,1],[0,0,0,1],[-1,0,-1,1]] (by decide) node574
  · exact .castRows _ [[0,1,0,0],[-1,1,0,0],[0,0,1,0],[0,0,0,1]] (by decide) node453
  · exact .castRows _ [[-1,2,-1,0],[-2,2,-1,0],[1,-1,1,1],[1,-1,1,0]] (by decide) node603
  · exact .castRows _ [[0,1,0,0],[1,0,1,0],[0,0,1,0],[0,0,0,1]] (by decide) node604

theorem node631 : DAG.Cert u v [(1,0,0,0,-4,6),(0,1,0,0,-2,4),(0,0,1,0,-6,8),(0,0,0,2,4,-6)] := by
  apply DAG.Cert.branch _ false perm0312
  apply six
  · exact .castRows _ [[-1,0,0,0,0],[-1,-1,1,0,0],[-2,-2,0,1,0],[1,1,0,0,1],[-1,-1,0,0,0]] (by decide) node632
  · exact .castRows _ [[2,1,2,0,2],[1,0,2,0,1],[3,0,3,1,3],[-2,0,-2,0,-1],[1,0,1,0,1]] (by decide) node299
  · exact .castRows _ [[-1,1,0,-1,0],[-1,0,1,-1,0],[-1,0,0,0,0],[0,0,0,0,1],[-1,0,0,-1,0]] (by decide) node633
  · exact .castRows _ [[1,0,1,0,1],[1,-1,2,0,1],[1,-1,1,1,1],[0,0,0,0,1],[1,-1,1,0,1]] (by decide) node638
  · exact .castRows _ [[-1,2,0,-1,0],[-1,1,1,-1,0],[-2,2,0,-1,0],[1,-1,0,1,1],[-1,1,0,-1,0]] (by decide) node632
  · exact .castRows _ [[-1,1,1,-1,1],[-1,0,2,-1,1],[-1,0,1,0,1],[0,0,0,0,1],[-1,0,1,-1,1]] (by decide) node643

theorem node691 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,2,-2),(0,0,1,0,2,0),(0,0,0,4,0,-4)] := by
  apply DAG.Cert.branch _ false perm1032
  apply six
  · exact .castRows _ [[0,1,0,0,0],[1,1,1,0,-1],[0,0,0,1,0],[1,1,0,0,0],[1,1,0,0,-1]] (by decide) node692
  · exact .castRows _ [[0,1,0,0,0],[-1,0,0,0,1],[-1,0,-1,1,1],[0,0,0,0,1],[1,0,1,0,-1]] (by decide) node696
  · exact .castRows _ [[-1,1,0,-1,0],[1,0,1,1,-1],[0,0,0,1,0],[1,0,0,1,0],[2,0,0,2,-1]] (by decide) node695
  · exact .castRows _ [[0,1,0,0,0],[-1,1,0,0,0],[-1,1,-1,1,0],[0,0,0,0,1],[1,-1,1,0,0]] (by decide) node697
  · exact .castRows _ [[1,0,0,1,0],[-1,1,1,-1,-1],[0,0,0,1,0],[-1,1,0,-1,0],[-2,2,0,-2,-1]] (by decide) node695
  · exact .castRows _ [[-1,1,1,-1,-1],[1,0,0,1,0],[0,0,0,1,0],[-1,0,1,-1,0],[-2,0,2,-2,-1]] (by decide) node661

theorem node702 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,2,0),(0,0,1,2,2,-2),(0,0,0,4,0,-4)] := by
  apply DAG.Cert.branch _ false perm1023
  apply six
  · exact .castRows _ [[0,1,0,0,0],[0,0,1,0,0],[1,1,0,1,-1],[1,1,0,0,0],[1,1,0,0,-1]] (by decide) node703
  · exact .castRows _ [[-1,1,-1,0,0],[0,0,1,0,0],[1,0,1,1,-1],[1,0,1,0,0],[2,0,2,0,-1]] (by decide) node707
  · exact .castRows _ [[0,1,0,0,0],[-1,0,1,-1,1],[-1,0,0,0,1],[0,0,0,0,1],[1,0,0,1,-1]] (by decide) node708
  · exact .castRows _ [[1,0,1,0,0],[0,0,1,0,0],[-1,1,-1,1,-1],[-1,1,-1,0,0],[-2,2,-2,0,-1]] (by decide) node707
  · exact .castRows _ [[0,1,0,0,0],[-1,1,1,-1,0],[-1,1,0,0,0],[0,0,0,0,1],[1,-1,0,1,0]] (by decide) node709
  · exact .castRows _ [[1,1,-1,1,-1],[0,0,1,0,0],[-1,0,1,0,0],[1,0,-1,1,0],[2,0,-2,2,-1]] (by decide) node280

theorem node723 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,-1,2,0,-2),(0,0,0,0,2,-2)] := by
  apply DAG.Cert.branch _ false perm0231
  apply six
  · exact .castRows _ [[-1,0,0,-1],[-1,-1,1,-1],[1,1,0,1],[0,0,0,1]] (by decide) node724
  · exact .castRows _ [[0,1,0,0],[-1,0,0,0],[-1,0,-1,0],[0,0,0,1]] (by decide) node725
  · exact .castRows _ [[0,1,0,0],[-1,0,1,0],[-1,0,0,0],[0,0,0,1]] (by decide) node711
  · exact .castRows _ [[0,1,0,0],[-1,1,0,1],[-1,1,-1,1],[0,0,0,1]] (by decide) node292
  · exact .castRows _ [[0,1,0,0],[-1,1,1,1],[-1,1,0,1],[0,0,0,1]] (by decide) node732
  · exact .castRows _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[0,0,0,1]] (by decide) node744

end Sun34.Four
