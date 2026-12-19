import FourPerms

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node326 : DAG.Cert u v [(1,0,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node327 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,2,0),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node328 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,2,-4),(0,0,0,0,4,-4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node330 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node331 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,4,0,-4)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0] (by decide)

theorem node334 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,-2,2),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node335 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,-2,0),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node337 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node339 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,1,0,0,2),(0,0,0,2,0,4),(0,0,0,0,2,0),(0,0,0,0,0,6)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0,0] (by decide)

theorem node340 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,4,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node342 : DAG.Cert u v [(1,0,0,0,2,4),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,2,0),(0,0,0,0,4,4),(0,0,0,0,0,6)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node345 : DAG.Cert u v [(1,0,0,0,0,6),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,2),(0,0,0,0,2,0),(0,0,0,0,0,8)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node347 : DAG.Cert u v [(1,0,0,2,0,0),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,-1,0,0,0] (by decide)

theorem node348 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,4,0,-4),(0,0,0,0,2,-2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node350 : DAG.Cert u v [(1,0,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node352 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node353 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,2),(0,0,1,0,0,2),(0,0,0,4,0,0),(0,0,0,0,1,3),(0,0,0,0,0,4)] := 
  .dup _ true 2 3 (by decide) [0,0,0,0,1,-1] (by decide)

theorem node354 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,4,0,0),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node357 : DAG.Cert u v [(1,0,0,0,0,6),(0,1,0,0,0,4),(0,0,1,0,0,2),(0,0,0,2,0,2),(0,0,0,0,1,7),(0,0,0,0,0,8)] := 
  .dup _ true 2 3 (by decide) [0,0,0,0,1,-1] (by decide)

theorem node358 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node359 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node360 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0),(0,0,1,0,0,2),(0,0,0,4,0,-4)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0] (by decide)

theorem node362 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,-2,0)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0] (by decide)

theorem node367 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,6),(0,0,1,0,0,2),(0,0,0,2,0,4),(0,0,0,0,1,0),(0,0,0,0,0,8)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node368 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,4),(0,0,0,0,2,4),(0,0,0,0,0,8)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0,0] (by decide)

theorem node369 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,2),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,4,0)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node370 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,-2,0),(0,0,1,0,0,0),(0,0,0,4,-4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node372 : DAG.Cert u v [(1,0,0,0,2,2),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,2,0),(0,0,0,0,4,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node373 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,2,-2),(0,0,0,0,4,-2)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0] (by decide)

theorem node374 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0),(0,0,1,0,0,2),(0,0,0,4,-2,-2)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0] (by decide)

theorem node376 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,-2,0,0),(0,0,1,0,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node377 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,-4),(0,0,0,0,2,-2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

end Sun34.Four
