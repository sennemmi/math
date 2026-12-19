import FourPerms

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node3 : DAG.Cert u v [(1,0,0,0,0,0),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0] (by decide)

theorem node5 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node6 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,-2),(0,0,1,0,0,-2),(0,0,0,2,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0] (by decide)

theorem node7 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,0,2,0,2),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0] (by decide)

theorem node8 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,-2),(0,0,1,0,0,0),(0,0,0,2,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node10 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,2),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node11 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node12 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,1,0,0,2),(0,0,0,2,0,4),(0,0,0,0,2,4),(0,0,0,0,0,6)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0,0] (by decide)

theorem node14 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node15 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node16 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node17 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,6),(0,0,1,0,0,4),(0,0,0,1,1,6),(0,0,0,0,2,6),(0,0,0,0,0,8)] := 
  .dup _ true 1 2 (by decide) [0,0,0,1,-1,0] (by decide)

theorem node19 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,0),(0,0,0,0,2,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node20 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,1),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node21 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,1,0,3),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node22 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,6),(0,0,1,0,0,4),(0,0,0,1,0,3),(0,0,0,0,1,7),(0,0,0,0,0,8)] := 
  .dup _ true 2 3 (by decide) [0,0,0,0,1,-1] (by decide)

theorem node23 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,6),(0,0,1,0,0,4),(0,0,0,1,0,3),(0,0,0,0,1,3),(0,0,0,0,0,8)] := 
  .dup _ true 1 2 (by decide) [0,0,0,1,-1,0] (by decide)

theorem node25 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node26 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,0),(0,0,0,0,1,1),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node27 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,2),(0,0,0,0,1,3),(0,0,0,0,0,4)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node28 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,6),(0,0,1,0,0,4),(0,0,0,1,0,7),(0,0,0,0,1,3),(0,0,0,0,0,8)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node29 : DAG.Cert u v [(1,0,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 0 3 (by decide) [0,-1,0,0] (by decide)

theorem node30 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,0),(0,0,0,2,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0] (by decide)

theorem node31 : DAG.Cert u v [(1,0,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 1 3 (by decide) [1,-1,0,0] (by decide)

theorem node34 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,-1,0,0,0),(0,0,0,1,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node36 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,1,0,1,2),(0,0,2,0,1,0),(0,0,0,1,1,2),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ true 1 2 (by decide) [0,0,0,1,-1,0] (by decide)

theorem node38 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,1,0,0,0),(0,0,2,0,0,0),(0,0,0,1,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node39 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,1,0,1,0),(0,0,2,0,1,0),(0,0,0,1,1,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node40 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,1,0,0,3),(0,0,2,0,0,1),(0,0,0,1,0,1),(0,0,0,0,1,3),(0,0,0,0,0,4)] := 
  .dup _ true 2 3 (by decide) [0,0,0,0,1,-1] (by decide)

theorem node41 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,1,0,1,0),(0,0,2,0,1,0),(0,0,0,1,1,0),(0,0,0,0,2,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node42 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,1,0,0,1),(0,0,2,0,0,3),(0,0,0,1,0,3),(0,0,0,0,1,1),(0,0,0,0,0,4)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node43 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,1,0,1,0),(0,0,2,0,1,0),(0,0,0,1,1,1),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

end Sun34.Four
