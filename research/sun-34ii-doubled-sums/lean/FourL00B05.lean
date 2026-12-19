import FourPerms

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node231 : DAG.Cert u v [(1,0,0,0,0,0),(0,2,0,1,1,0),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node232 : DAG.Cert u v [(1,0,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,1),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node234 : DAG.Cert u v [(1,0,0,0,0,0),(0,2,0,0,0,1),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,1,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node235 : DAG.Cert u v [(1,0,0,0,0,0),(0,2,0,0,1,1),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node236 : DAG.Cert u v [(1,0,0,0,0,0),(0,2,0,0,1,1),(0,0,1,0,0,0),(0,0,0,1,1,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node238 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,1,0,4,0),(0,0,0,2,-2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node239 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,2,0),(0,0,1,0,4,-2),(0,0,0,2,-2,0)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0] (by decide)

theorem node240 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,-1,0,0,0),(0,0,0,2,-2,0)] := 
  .dup _ false 2 3 (by decide) [0,1,0] (by decide)

theorem node241 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0)] := 
  .dup _ false 1 2 (by decide) [1,-1] (by decide)

theorem node243 : DAG.Cert u v [(1,0,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,-2)] := 
  .dup _ false 1 3 (by decide) [1,-1,0] (by decide)

theorem node246 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,4,0,0),(0,0,0,0,2,0)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node247 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,2,0),(0,0,0,0,4,0)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0] (by decide)

theorem node248 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,0,0)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0] (by decide)

theorem node250 : DAG.Cert u v [(1,0,0,0,4,0),(0,1,0,0,2,0),(0,0,1,0,0,0),(0,0,0,2,4,0),(0,0,0,0,8,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node251 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,4,0)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node252 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,0,2),(0,0,0,0,4,2),(0,0,0,0,0,4)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0,0] (by decide)

theorem node255 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,1,0,0),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node256 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,1,0),(0,0,0,0,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node257 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,1,3),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node258 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node259 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,4),(0,0,0,0,2,6),(0,0,0,0,0,8)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0,0] (by decide)

theorem node261 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,2,-2),(0,0,0,0,4,-2)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0] (by decide)

theorem node262 : DAG.Cert u v [(1,0,0,0,-2,0),(0,1,0,0,2,0),(0,0,1,0,0,0),(0,0,0,2,2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

theorem node264 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,-2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node265 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,2),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node267 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node268 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,-2),(0,0,0,0,2,0)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node270 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,2),(0,0,0,0,1,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node271 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,1,0,3),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node273 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,4),(0,0,1,0,0,2),(0,0,0,2,0,-2),(0,0,0,0,2,-4)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0] (by decide)

theorem node274 : DAG.Cert u v [(1,0,0,0,0,-2),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,2),(0,0,0,0,2,0)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node276 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,2,0),(0,0,1,0,0,0),(0,0,0,2,-2,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

end Sun34.Four
