import FourPerms

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node614 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,6),(0,0,1,0,0,4),(0,0,0,2,0,6),(0,0,0,0,1,0),(0,0,0,0,0,8)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node615 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,6),(0,0,1,0,0,4),(0,0,0,1,0,7),(0,0,0,0,2,0),(0,0,0,0,0,8)] := 
  .dup _ true 1 3 (by decide) [0,0,0,1,0,-1] (by decide)

theorem node616 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,0),(0,0,1,0,0,4),(0,0,0,2,0,4),(0,0,0,0,2,0),(0,0,0,0,0,6)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node621 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,6),(0,0,1,0,0,0),(0,0,0,2,0,4),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node622 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,2,0),(0,0,0,2,0,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node623 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,2,2),(0,0,0,2,0,0),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node624 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,2,-2),(0,0,0,2,0,0),(0,0,0,0,4,-4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node628 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,2,0),(0,0,1,2,2,0),(0,0,0,4,2,0),(0,0,0,0,4,0),(0,0,0,0,0,1)] := 
  .dup _ true 0 3 (by decide) [0,0,0,0,0,-1] (by decide)

theorem node629 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,2,0,2),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node630 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,2,0,0),(0,0,0,0,2,-2)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0] (by decide)

theorem node632 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,0),(0,0,1,0,2,0),(0,0,0,2,0,-2),(0,0,0,0,4,-4)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0] (by decide)

theorem node635 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,2),(0,0,1,0,2,0),(0,0,0,2,0,0),(0,0,0,0,4,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node636 : DAG.Cert u v [(1,0,0,0,0,6),(0,1,0,0,0,0),(0,0,1,0,0,4),(0,0,0,2,0,2),(0,0,0,0,2,4),(0,0,0,0,0,8)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node637 : DAG.Cert u v [(1,0,0,0,0,6),(0,1,0,0,0,4),(0,0,1,0,0,0),(0,0,0,2,0,2),(0,0,0,0,2,0),(0,0,0,0,0,8)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node639 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,4),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,6)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node640 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,4,0),(0,0,1,0,0,0),(0,0,0,2,4,0),(0,0,0,0,6,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node642 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,2),(0,0,0,0,2,2),(0,0,0,0,0,6)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node645 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,8),(0,0,1,0,0,0),(0,0,0,2,0,6),(0,0,0,0,2,4),(0,0,0,0,0,10)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node646 : DAG.Cert u v [(1,0,0,0,0,8),(0,1,0,0,0,0),(0,0,1,0,0,6),(0,0,0,2,0,2),(0,0,0,0,2,6),(0,0,0,0,0,10)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node647 : DAG.Cert u v [(1,0,0,0,-2,4),(0,1,0,0,-2,4),(0,0,1,0,-4,6),(0,0,0,2,2,-4)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0] (by decide)

theorem node649 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,-1,0,0,0),(0,0,0,2,0,-2)] := 
  .dup _ false 2 3 (by decide) [0,1,0] (by decide)

theorem node650 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0),(0,0,1,0,0,2)] := 
  .dup _ false 1 2 (by decide) [1,-1,0] (by decide)

theorem node654 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,4),(0,0,0,2,0,0),(0,0,0,0,2,-4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node655 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,4),(0,0,0,0,2,0),(0,0,0,0,0,8)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node657 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,2),(0,0,0,0,2,0),(0,0,0,0,0,6)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node659 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,1,0,2,0),(0,0,0,1,3,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node660 : DAG.Cert u v [(1,0,0,0,-2,0),(0,1,0,0,0,0),(0,0,1,0,2,0),(0,0,0,2,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node661 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,2),(0,0,1,0,2,0),(0,0,0,2,2,-4),(0,0,0,0,4,-4)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0] (by decide)

theorem node664 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,2),(0,0,1,0,2,0),(0,0,0,2,2,0),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0,0] (by decide)

theorem node665 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,-2),(0,0,1,0,2,0),(0,0,0,2,0,0),(0,0,0,0,4,-4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node667 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node668 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,0),(0,0,1,0,0,6),(0,0,0,2,0,4),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

end Sun34.Four
