import FourPerms

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node550 : DAG.Cert u v [(1,0,0,0,2,-2),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,2,-2),(0,0,0,0,4,-4)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node552 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,2),(0,0,1,0,0,4),(0,0,0,2,0,4),(0,0,0,0,2,6),(0,0,0,0,0,8)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0,0] (by decide)

theorem node554 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,2,2),(0,0,0,2,0,0),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node555 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,2,-2),(0,0,0,2,0,0),(0,0,0,0,4,-4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node557 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,2,0,0),(0,0,0,4,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0] (by decide)

theorem node558 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,2,0),(0,0,0,2,0,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node559 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,2,2,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node564 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,2),(0,0,1,0,0,6),(0,0,0,2,0,4),(0,0,0,0,1,0),(0,0,0,0,0,8)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node565 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,2,2),(0,0,0,2,0,0),(0,0,0,0,4,0)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node566 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,2,-2,0),(0,0,0,4,-4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node568 : DAG.Cert u v [(1,0,0,0,2,2),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,2,0),(0,0,0,0,4,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node569 : DAG.Cert u v [(1,0,0,2,0,0),(0,0,1,2,0,0),(0,0,0,0,2,-2)] := 
  .dup _ false 1 3 (by decide) [1,-1,0] (by decide)

theorem node570 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,-2,2),(0,0,1,2,-2,2)] := 
  .dup _ false 2 3 (by decide) [0,1,-1] (by decide)

theorem node572 : DAG.Cert u v [(1,0,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,-2),(0,0,0,0,2,-4)] := 
  .dup _ false 0 3 (by decide) [0,-1,0,0] (by decide)

theorem node573 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,0),(0,0,1,0,-2,4),(0,0,0,2,0,-2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0] (by decide)

theorem node577 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,1,0,0,6),(0,0,0,1,0,7),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node579 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,0),(0,0,1,0,0,6),(0,0,0,2,0,6),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node583 : DAG.Cert u v [(1,0,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node585 : DAG.Cert u v [(1,0,0,0,0,2),(0,2,0,0,0,1),(0,0,1,0,0,4),(0,0,0,1,0,2),(0,0,0,0,1,0),(0,0,0,0,0,6)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node586 : DAG.Cert u v [(1,0,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node588 : DAG.Cert u v [(1,0,0,0,0,2),(0,2,0,0,1,2),(0,0,1,0,0,1),(0,0,0,1,0,2),(0,0,0,0,2,0),(0,0,0,0,0,3)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node589 : DAG.Cert u v [(1,0,0,0,0,0),(0,2,0,0,1,1),(0,0,1,0,0,0),(0,0,0,1,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node590 : DAG.Cert u v [(1,0,0,0,0,2),(0,0,1,0,0,4),(0,0,0,1,0,2),(0,0,0,0,1,0),(0,0,0,0,0,6)] := 
  .dup _ true 0 2 (by decide) [0,0,0,-1,0] (by decide)

theorem node592 : DAG.Cert u v [(1,0,0,0,0,2),(0,2,0,0,0,5),(0,0,1,0,0,4),(0,0,0,1,0,2),(0,0,0,0,1,0),(0,0,0,0,0,6)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node595 : DAG.Cert u v [(1,0,0,0,0,2),(0,2,0,0,1,0),(0,0,1,0,0,1),(0,0,0,1,0,2),(0,0,0,0,2,0),(0,0,0,0,0,3)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node598 : DAG.Cert u v [(1,0,0,0,0,0),(0,2,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,1,0),(0,0,0,0,2,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node599 : DAG.Cert u v [(1,0,0,0,0,0),(0,2,0,1,0,0),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node602 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,1,0,0,-2),(0,0,0,2,0,-2),(0,0,0,0,2,-6)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0] (by decide)

theorem node603 : DAG.Cert u v [(1,0,0,0,0,0),(0,0,1,0,-2,0),(0,0,0,2,0,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0] (by decide)

theorem node606 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,4),(0,0,0,0,2,2),(0,0,0,0,0,6)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node609 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,0),(0,0,1,0,2,2),(0,0,0,1,0,3),(0,0,0,0,4,2),(0,0,0,0,0,4)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node611 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,2),(0,0,1,0,2,0),(0,0,0,1,0,3),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

end Sun34.Four
