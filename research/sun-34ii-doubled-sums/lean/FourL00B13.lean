import FourPerms

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node669 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,2),(0,0,1,0,2,0),(0,0,0,2,0,0),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node670 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,2),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node672 : DAG.Cert u v [(1,0,0,0,2,2),(0,1,0,0,0,0),(0,0,1,0,2,0),(0,0,0,2,2,2),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node674 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,2,0),(0,0,1,0,2,0),(0,0,0,4,0,0),(0,0,0,0,4,0),(0,0,0,0,0,1)] := 
  .dup _ true 0 3 (by decide) [0,0,0,0,0,-1] (by decide)

theorem node677 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,2,0),(0,0,1,0,2,0),(0,0,0,4,2,0),(0,0,0,0,4,0),(0,0,0,0,0,1)] := 
  .dup _ true 0 3 (by decide) [0,0,0,0,0,-1] (by decide)

theorem node678 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,2),(0,0,1,0,0,0),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node681 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,-2),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,2,0)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node682 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,-2),(0,0,1,0,2,0),(0,0,0,2,0,0),(0,0,0,0,4,0)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node685 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,4),(0,0,0,2,0,0),(0,0,0,0,2,4),(0,0,0,0,0,8)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node687 : DAG.Cert u v [(1,0,0,0,0,10),(0,1,0,0,0,0),(0,0,1,0,0,4),(0,0,0,2,0,2),(0,0,0,0,2,8),(0,0,0,0,0,12)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node690 : DAG.Cert u v [(1,0,0,0,6,0),(0,1,0,0,0,0),(0,0,1,0,2,0),(0,0,0,2,2,0),(0,0,0,0,8,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node694 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,0),(0,0,1,0,2,0),(0,0,0,2,0,2),(0,0,0,0,4,2),(0,0,0,0,0,4)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0,0] (by decide)

theorem node695 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,2),(0,0,1,0,2,0),(0,0,0,2,0,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node696 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,-2),(0,0,1,0,0,0),(0,0,0,4,0,-4),(0,0,0,0,2,0)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node698 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,1,0,0,4),(0,0,0,2,0,-2),(0,0,0,0,2,-4)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0] (by decide)

theorem node699 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,4,0,-2),(0,0,1,2,0,0)] := 
  .dup _ false 1 3 (by decide) [1,0,-1] (by decide)

theorem node701 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,0),(0,0,1,0,2,0),(0,0,0,2,0,-2)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0] (by decide)

theorem node707 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,2,2),(0,0,0,2,0,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node708 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,2,0,-2),(0,0,0,4,0,-4),(0,0,0,0,2,0)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node710 : DAG.Cert u v [(1,0,0,0,0,6),(0,1,0,0,0,4),(0,0,1,0,0,0),(0,0,0,2,0,2),(0,0,0,0,2,4),(0,0,0,0,0,8)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node711 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,4,0,-2),(0,0,1,2,0,0),(0,0,0,0,2,-2)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0] (by decide)

theorem node713 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,-4),(0,0,1,0,0,-2),(0,0,0,2,0,0),(0,0,0,0,2,0)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node715 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,2,-2),(0,0,1,0,0,0),(0,0,0,2,2,-2),(0,0,0,0,4,-2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node716 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,1,0,4,-2),(0,0,0,2,4,-4),(0,0,0,0,6,-4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node720 : DAG.Cert u v [(1,0,0,0,0,8),(0,1,0,0,0,6),(0,0,1,0,0,0),(0,0,0,2,0,2),(0,0,0,0,2,6),(0,0,0,0,0,10)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node721 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,0),(0,0,1,0,0,8),(0,0,0,2,0,6),(0,0,0,0,2,4),(0,0,0,0,0,10)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node722 : DAG.Cert u v [(1,0,0,0,4,-2),(0,1,0,0,4,-2),(0,0,1,0,0,2),(0,0,0,2,2,-4),(0,0,0,0,6,-6)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0] (by decide)

theorem node724 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,-1,0,0,0),(0,0,0,2,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 2 3 (by decide) [0,1,0,0] (by decide)

theorem node726 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,-2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node729 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,2,0,2),(0,0,0,4,0,2),(0,0,0,0,1,3),(0,0,0,0,0,4)] := 
  .dup _ true 2 3 (by decide) [0,0,0,0,1,-1] (by decide)

theorem node730 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,2),(0,0,1,0,0,0),(0,0,0,2,0,-4),(0,0,0,0,2,-2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node731 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,4),(0,0,0,2,0,0),(0,0,0,0,2,-2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

end Sun34.Four
