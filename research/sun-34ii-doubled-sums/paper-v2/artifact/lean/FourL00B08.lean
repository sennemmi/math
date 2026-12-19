import FourPerms

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node381 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node382 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,4),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,-2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node385 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,0,2,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0] (by decide)

theorem node389 : DAG.Cert u v [(1,0,0,0,4,0),(0,1,0,0,0,0),(0,0,1,0,2,0),(0,0,0,2,2,0),(0,0,0,0,6,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node390 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,-2),(0,0,0,2,0,0),(0,0,0,0,2,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node392 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,0,2,0),(0,0,0,4,2,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node393 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,4,0,-2),(0,0,0,0,2,0)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node395 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,0,4,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node398 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,2,0,0),(0,0,0,4,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node399 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,2,0,0),(0,0,0,4,0,0),(0,0,0,0,2,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node400 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,1,1,2),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node401 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,2,0,2),(0,0,0,4,0,0),(0,0,0,0,1,3),(0,0,0,0,0,4)] := 
  .dup _ true 2 3 (by decide) [0,0,0,0,1,-1] (by decide)

theorem node402 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node403 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,2,0,0),(0,0,0,4,0,0),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0,0] (by decide)

theorem node404 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node405 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,4,0,-4),(0,0,0,0,2,-2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node407 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node410 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,1,0,3),(0,0,0,0,1,3),(0,0,0,0,0,4)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node412 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,2,0,0),(0,0,0,4,0,-4),(0,0,0,0,2,-2)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0] (by decide)

theorem node413 : DAG.Cert u v [(1,0,0,0,4,-2),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,2,-4),(0,0,0,0,6,-6)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0] (by decide)

theorem node415 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,2,2,0),(0,0,0,4,2,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node416 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,4),(0,0,0,2,0,0),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node419 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,2,0,2),(0,0,0,4,0,2),(0,0,0,0,1,0),(0,0,0,0,0,4)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node420 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,2,0,0),(0,0,0,4,0,0),(0,0,0,0,1,1),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node421 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,4),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node422 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,2,0,0),(0,0,0,4,-2,-2)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0] (by decide)

theorem node423 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,4,-2,0),(0,0,1,2,0,0)] := 
  .dup _ false 1 3 (by decide) [1,0,-1] (by decide)

theorem node425 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,0),(0,0,0,2,0,-2),(0,0,0,0,2,-4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0] (by decide)

theorem node428 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,1,0,0,4),(0,0,0,2,0,4),(0,0,0,0,2,0),(0,0,0,0,0,6)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0,0] (by decide)

theorem node430 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,6),(0,0,1,0,0,4),(0,0,0,1,0,7),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node434 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,2,0,0,1),(0,0,0,1,0,2),(0,0,0,0,1,0),(0,0,0,0,0,6)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node435 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,0,1,0,2),(0,0,0,0,1,0),(0,0,0,0,0,6)] := 
  .dup _ true 0 2 (by decide) [0,0,0,-1,0] (by decide)

end Sun34.Four
