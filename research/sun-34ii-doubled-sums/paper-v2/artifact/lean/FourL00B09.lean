import FourPerms

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node437 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,1),(0,0,2,0,1,2),(0,0,0,1,0,2),(0,0,0,0,2,0),(0,0,0,0,0,3)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node439 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,2,0,0,5),(0,0,0,1,0,2),(0,0,0,0,1,0),(0,0,0,0,0,6)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node442 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,2,1,0,1),(0,0,0,2,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node445 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,2,0,0,3),(0,0,0,1,0,2),(0,0,0,0,1,0),(0,0,0,0,0,6)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node447 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,6),(0,0,1,0,0,0),(0,0,0,2,0,6),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node448 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,8),(0,0,1,0,0,8),(0,0,0,2,0,8),(0,0,0,0,2,4),(0,0,0,0,0,10)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0,0] (by decide)

theorem node450 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,-2),(0,0,1,0,0,2),(0,0,0,2,0,-2),(0,0,0,0,2,-6)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0] (by decide)

theorem node451 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,-2,4),(0,0,1,0,0,0),(0,0,0,2,0,-2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0] (by decide)

theorem node452 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,-2,0),(0,0,0,2,0,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0] (by decide)

theorem node453 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,-2,4),(0,0,1,0,-2,4),(0,0,0,2,0,-2)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0] (by decide)

theorem node456 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,4),(0,0,0,0,2,2),(0,0,0,0,0,6)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node457 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,-2,0),(0,0,1,0,-2,0),(0,0,0,2,0,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node460 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,2,0),(0,0,0,1,0,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node461 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,2,0),(0,0,0,2,0,0),(0,0,0,0,4,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node462 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,0),(0,0,1,0,2,2),(0,0,0,1,0,3),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node464 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,2),(0,0,1,0,2,0),(0,0,0,1,0,3),(0,0,0,0,4,2),(0,0,0,0,0,4)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node466 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,1,0,0,0),(0,0,0,2,0,4),(0,0,0,0,2,0),(0,0,0,0,0,6)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node468 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,1,0,0,6),(0,0,0,2,0,6),(0,0,0,0,1,0),(0,0,0,0,0,8)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node469 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,1,0,0,6),(0,0,0,1,0,7),(0,0,0,0,2,0),(0,0,0,0,0,8)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node470 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,4,-2,0),(0,0,1,4,-2,0)] := 
  .dup _ false 2 3 (by decide) [0,1,-1] (by decide)

theorem node474 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,2,0,2),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node475 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,0),(0,0,1,0,2,0),(0,0,0,2,0,2),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0,0] (by decide)

theorem node478 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,2,0),(0,0,0,1,0,0),(0,0,0,0,4,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node479 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,2,0),(0,0,0,1,0,1),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node480 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,2),(0,0,1,0,2,0),(0,0,0,2,0,0),(0,0,0,0,4,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node481 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,4,0,0),(0,0,1,0,0,0),(0,0,0,6,0,-2),(0,0,0,0,2,0)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node482 : DAG.Cert u v [(1,0,0,0,0,-2),(0,1,0,0,0,0),(0,0,1,0,0,-4),(0,0,0,2,0,2),(0,0,0,0,2,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node484 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,2,0,-2),(0,0,0,4,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node485 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,4,0,-2),(0,0,1,0,0,0),(0,0,0,6,0,-4),(0,0,0,0,2,-2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node488 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,4,0,0),(0,0,1,6,0,0),(0,0,0,8,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node490 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,1),(0,0,1,2,0,1),(0,0,0,4,0,1),(0,0,0,0,1,1),(0,0,0,0,0,2)] := 
  .dup _ true 2 3 (by decide) [0,0,0,0,1,-1] (by decide)

theorem node491 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,1),(0,0,1,2,0,1),(0,0,0,4,0,1),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

end Sun34.Four
