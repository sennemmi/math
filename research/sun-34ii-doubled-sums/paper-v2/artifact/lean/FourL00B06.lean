import FourPerms

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace Sun34.Four
theorem node278 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,2,0),(0,0,1,0,0,0),(0,0,0,1,3,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node280 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,2,-4),(0,0,0,0,4,-4)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0] (by decide)

theorem node281 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,0,2,-2)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0] (by decide)

theorem node282 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,0,-2),(0,0,0,0,4,-4)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0] (by decide)

theorem node284 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,4,0,2),(0,0,0,0,2,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node285 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,2,0),(0,0,1,0,0,0),(0,0,0,4,2,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node287 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,4,0,0),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0,0] (by decide)

theorem node288 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,0,6),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node289 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,4,0,-4),(0,0,0,0,2,-2)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0] (by decide)

theorem node291 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,0,-2)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0] (by decide)

theorem node292 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0),(0,0,1,0,0,2),(0,0,0,0,2,-2)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0] (by decide)

theorem node295 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,2,2,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node296 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,2),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0,0] (by decide)

theorem node297 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,2,0),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0,0,0] (by decide)

theorem node298 : DAG.Cert u v [(1,0,0,0,2,0),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,2,-2),(0,0,0,0,4,-2)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0] (by decide)

theorem node299 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0] (by decide)

theorem node300 : DAG.Cert u v [(1,0,0,0,-2,4),(0,1,0,0,0,2),(0,0,1,0,0,2),(0,0,0,2,2,-4)] := 
  .dup _ false 2 3 (by decide) [0,1,-1,0] (by decide)

theorem node303 : DAG.Cert u v [(1,0,0,0,0,2),(0,1,0,0,2,0),(0,0,1,0,0,2),(0,0,0,2,0,2),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 1 3 (by decide) [1,0,-1,0,0,0] (by decide)

theorem node304 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,-2),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,4,-4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0] (by decide)

theorem node306 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,4),(0,0,1,0,0,2),(0,0,0,2,0,4),(0,0,0,0,2,6),(0,0,0,0,0,8)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0,0] (by decide)

theorem node307 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,2),(0,0,1,0,0,2),(0,0,0,2,0,0),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node308 : DAG.Cert u v [(1,0,0,0,0,0),(0,1,0,0,2,0),(0,0,1,0,0,0),(0,0,0,2,0,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 1 (by decide) [-1,0,0,0,0,0] (by decide)

theorem node309 : DAG.Cert u v [(1,0,0,0,0,4),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,0,4),(0,0,0,0,2,2),(0,0,0,0,0,8)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node310 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,2,0),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node313 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,2),(0,0,1,0,0,2),(0,0,0,4,0,0),(0,0,0,0,1,0),(0,0,0,0,0,4)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node314 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,2,0),(0,0,0,0,0,1)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node315 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0),(0,0,1,0,0,0),(0,0,0,4,0,0),(0,0,0,0,1,1),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0,0] (by decide)

theorem node316 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0),(0,0,1,0,0,2),(0,0,0,4,0,0),(0,0,0,0,2,2),(0,0,0,0,0,4)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0,0] (by decide)

theorem node317 : DAG.Cert u v [(1,0,0,0,2,2),(0,1,0,0,0,0),(0,0,1,0,0,2),(0,0,0,2,2,2),(0,0,0,0,4,0),(0,0,0,0,0,4)] := 
  .dup _ false 0 2 (by decide) [0,-1,0,0,0,0] (by decide)

theorem node319 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,0),(0,0,1,0,0,2),(0,0,0,4,0,-2),(0,0,0,0,2,-2)] := 
  .dup _ false 1 2 (by decide) [1,-1,0,0,0] (by decide)

theorem node321 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,0,2),(0,0,1,0,0,2),(0,0,0,4,0,2),(0,0,0,0,1,0),(0,0,0,0,0,4)] := 
  .dup _ true 0 2 (by decide) [0,0,0,0,-1,0] (by decide)

theorem node322 : DAG.Cert u v [(1,0,0,2,0,0),(0,1,0,2,2,0),(0,0,1,0,0,0),(0,0,0,0,4,0),(0,0,0,0,0,2)] := 
  .dup _ false 0 3 (by decide) [0,0,-1,0,0] (by decide)

end Sun34.Four
