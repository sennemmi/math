import FourPerms

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node132 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,0,0,1),(0,0,0,1,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node133 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,0,0,1),(0,0,0,1,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node134 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,1,0),(0,0,2,0,0,1),(0,0,0,1,2,0),(0,0,0,0,3,0),(0,0,0,0,0,2)] := 
  .dup _ true 1 2 (by decide) [0,0,0,1,-1,0] (by decide)

theorem node135 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,0,1,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node137 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,0,1,0),(0,0,0,1,0,0),(0,0,0,0,2,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node138 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,0,0,0),(0,0,0,1,0,0),(0,0,0,0,1,1),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node140 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,1,0),(0,0,2,0,1,1),(0,0,0,1,2,0),(0,0,0,0,3,0),(0,0,0,0,0,2)] := 
  .dup _ true 1 2 (by decide) [0,0,0,1,-1,0] (by decide)

theorem node141 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,0,2,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node143 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,0,0,1),(0,0,0,2,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node144 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,0,0,1),(0,0,0,1,1,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node145 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,0,0,1),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node146 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,0,1,1,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node148 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,0,1,1),(0,0,0,1,1,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node149 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,1,0,1),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node151 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,1,0,0),(0,0,0,2,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node152 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,0,0,0),(0,0,0,1,0,1),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node155 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,0,1,1),(0,0,0,1,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node156 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,0,1,1),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node157 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,4,0),(0,0,1,0,0,0),(0,0,0,2,-2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node158 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,4,0),(0,0,1,0,4,0),(0,0,0,2,-2,0),(0,0,0,0,0,2)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0] (by decide)

theorem node161 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,4,0),(0,0,1,0,2,0),(0,0,0,2,4,0),(0,0,0,0,6,0),(0,0,0,0,0,2)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0,0] (by decide)

theorem node162 : DAG.Cert u v [(1,0,0,0,0,6),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,2),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node163 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,6),(0,0,1,0,0,6),(0,0,0,2,0,6),(0,0,0,0,2,6),(0,0,0,0,0,10)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0,0] (by decide)

theorem node166 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,1,0,2,2),(0,0,0,2,2,-2),(0,0,0,0,4,-2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node167 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,4,-2),(0,0,1,0,2,0),(0,0,0,2,-2,0)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0] (by decide)

theorem node170 : DAG.Cert u v [(1,0,0,0,2,0),(0,0,1,0,0,0),(0,0,0,2,2,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,-1,0,0,0] (by decide)

theorem node171 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,1,0,0,-2),(0,0,0,2,2,0),(0,0,0,0,4,0)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node172 : DAG.Cert u v [(1,0,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,2),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 1 3 (by decide) [1,-1,0,0,0] (by decide)

theorem node173 : DAG.Cert u v [(1,0,0,0,0,0),(0,0,1,0,0,-2),(0,0,0,2,0,0),(0,0,0,0,2,0)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0] (by decide)

theorem node175 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,2,0),(0,0,1,0,0,0),(0,0,0,2,2,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node179 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,2,0),(0,0,1,0,0,0),(0,0,0,2,2,0),(0,0,0,0,4,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node180 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,2,2),(0,0,1,0,0,2),(0,0,0,1,3,0),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ true 1 2 (by decide) [0,0,0,1,-1,0] (by decide)

end Sun34.Four
