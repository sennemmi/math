import FourPerms

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node84 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,1,0,0,0),(0,0,0,2,0,4),(0,0,0,0,2,4),(0,0,0,0,0,6)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node85 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,1,0,0,4),(0,0,0,2,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0] (by decide)

theorem node86 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,-1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node87 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,2,0),(0,0,0,2,-2,0)] := 
  .dup _ false 1 2 (by decide) [1,-1,0] (by decide)

theorem node88 : DAG.Cert u v [(1,0,0,0,2,0),(0,0,1,0,2,0),(0,0,0,2,-2,0)] := 
  .dup _ false 1 3 (by decide) [1,-1,0] (by decide)

theorem node91 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,0,2,2,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node92 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,-2),(0,0,1,0,0,0),(0,0,0,2,2,0),(0,0,0,0,4,0)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node93 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,-2),(0,0,0,2,0,0),(0,0,0,0,2,0)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0] (by decide)

theorem node94 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,-2),(0,0,1,0,0,-2),(0,0,0,2,2,0),(0,0,0,0,4,0)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0] (by decide)

theorem node96 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,-2),(0,0,1,0,0,-2),(0,0,0,2,0,0),(0,0,0,0,2,0)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node98 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,1,0,0),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node99 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,1,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node100 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,1,0,2,0),(0,0,0,2,2,0),(0,0,0,0,4,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node101 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,2),(0,0,1,0,2,2),(0,0,0,1,3,0),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ true 1 2 (by decide) [0,0,0,1,-1,0] (by decide)

theorem node102 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,1,0,2,0),(0,0,0,2,2,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node105 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,1,0,0),(0,0,0,0,1,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node106 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,1),(0,0,0,0,1,1),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node107 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,1,1,0),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node108 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,1),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node109 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,1,1),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node110 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,0,2,2,-2),(0,0,0,0,4,-2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0] (by decide)

theorem node113 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,4,0),(0,0,1,0,4,0),(0,0,0,2,4,0),(0,0,0,0,6,0),(0,0,0,0,0,2)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0,0] (by decide)

theorem node115 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,4,0),(0,0,1,0,6,0),(0,0,0,2,6,0),(0,0,0,0,8,0),(0,0,0,0,0,1)] := 
  .dup _ true 0 3 (by decide) [0,0,0,0,0,-1] (by decide)

theorem node116 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,4,0),(0,0,1,0,6,0),(0,0,0,1,7,0),(0,0,0,0,8,0),(0,0,0,0,0,2)] := 
  .dup _ true 1 2 (by decide) [0,0,0,1,-1,0] (by decide)

theorem node117 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,-2),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,0)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node119 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node120 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,6),(0,0,1,0,0,6),(0,0,0,2,0,4),(0,0,0,0,2,4),(0,0,0,0,0,8)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0,0] (by decide)

theorem node121 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,0),(0,0,1,0,0,4),(0,0,0,2,0,2),(0,0,0,0,2,2),(0,0,0,0,0,6)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node122 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node125 : DAG.Cert u v [(1,0,0,0,0,6),(0,1,0,0,0,2),(0,0,1,0,0,4),(0,0,0,1,1,2),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ true 1 2 (by decide) [0,0,0,1,-1,0] (by decide)

theorem node129 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,1,0),(0,0,0,1,2,0),(0,0,0,0,3,0),(0,0,0,0,0,2)] := 
  .dup _ true 1 2 (by decide) [0,0,1,-1,0] (by decide)

theorem node130 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,0,1,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

end Sun34.Four
