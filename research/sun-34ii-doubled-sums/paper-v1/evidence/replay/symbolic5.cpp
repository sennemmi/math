// Bounded search only: integer certificate must be replayed separately to claim a proof.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using I=long long;using V=array<I,8>;using Clock=chrono::steady_clock;
int n=5,D=8;struct Base{array<V,8> r{};int k=0;bool operator==(Base const&o)const {if(k!=o.k)return false;for(int i=0;i<k;i++)if(r[i]!=o.r[i])return false;return true;}};
struct hashB{size_t operator()(Base const&M)const{size_t u=M.k;for(int i=0;i<M.k;++i)for(int j=0;j<D;++j)u=(u^(size_t)M.r[i][j])*1099511628211ULL;return u;}};
struct Node{Base M;int type=-1;int key;array<int,10> c{};};
unordered_map<Base,int,hashB> db;vector<Node> nodes; vector<V> row,bad;vector<array<int,10>> masks;
int seconds,cap;Clock::time_point t0;
I flo(I a,I b){I r=a/b;if((a%b)!=0&&((a<0)!=(b<0)))--r;return r;}
void sub(V&v,I u,V const&r){if(!u)return;for(int j=0;j<D;j++){if(abs(r[j])>1000000000LL||abs(u)>1000000000LL||abs(v[j])>100000000000000000LL)throw runtime_error("range guard");v[j]-=u*r[j];}}
Base add(Base const&M,V v){array<V,9>u{};for(int i=0;i<M.k;++i)u[i]=M.r[i];u[M.k]=v;int m=M.k+1,k=0;for(int j=0;j<D;++j){int t=k;while(t<m&&!u[t][j])++t;if(t==m)continue;swap(u[t],u[k]);
 for(int i=k+1;i<m;i++)while(u[i][j]){I z=u[k][j]/u[i][j];sub(u[k],z,u[i]);swap(u[i],u[k]);}
 if(u[k][j]<0)for(auto&x:u[k])x=-x;
 for(int i=0;i<k;i++)sub(u[i],flo(u[i][j],u[k][j]),u[k]);if(++k==m)break;}
 Base out;out.k=k;for(int i=0;i<k;i++)out.r[i]=u[i];return out;}
V normal(Base const&M,V v){for(int i=0;i<M.k;i++){int j=0;while(!M.r[i][j])++j;sub(v,flo(v[j],M.r[i][j]),M.r[i]);}return v;}
V neg(V a){for(auto&x:a)x=-x;return a;}
V edge(int i,int j,int s){V v{};if(i)v[(n-1)*s+i-1]++;if(j)v[(n-1)*s+j-1]--;return v;}
int nd(V v){for(auto x:v)if(x){if(x<0)v=neg(v);break;}auto it=find(row.begin(),row.end(),v);if(it!=row.end())return int(it-row.begin());row.push_back(v);return int(row.size())-1;}
void setup(){for(int s=0;s<2;s++){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)bad.push_back(edge(i,j,s));array<int,5> p{0,1,2,3,4};
 do{array<int,10> a;int z=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){V x=edge(i,j,0),y=edge(p[i],p[j],1);for(int u=0;u<D;u++)x[u]=(1+s)*x[u]+(2-s)*y[u];a[z++]=nd(x);}masks.push_back(a);}while(next_permutation(p.begin(),p.end()));}}
int duplicated(Base const&M){for(int i=0;i<(int)bad.size();i++)if(normal(M,bad[i])==V{})return i;return -1;}
int states=0;int solve(Base const&M){auto it=db.find(M);if(it!=db.end())return it->second;int k=nodes.size();if(k>=cap||(k%128==0&&chrono::duration<double>(Clock::now()-t0).count()>seconds))throw runtime_error("cutoff");db.emplace(M,k);nodes.push_back({M});states++;int du=duplicated(M);if(du>=0){nodes[k].type=0;nodes[k].key=du;return k;}
 vector<V> residues(row.size());for(int i=0;i<(int)row.size();i++){auto u=normal(M,row[i]);residues[i]=min(u,normal(M,neg(u)));}
 int minlen=11;vector<int>cand;array<V,10>classes;
 for(int i=0;i<masks.size();++i){int len=0;bool ok=true;for(int a:masks[i]){if(residues[a]==V{}){ok=false;break;}if(find(classes.begin(),classes.begin()+len,residues[a])==classes.begin()+len)classes[len++]=residues[a];}
 if(!ok)continue;if(len<minlen){minlen=len;cand.clear();}if(len==minlen)cand.push_back(i);}
 if(cand.empty())throw runtime_error("surviving lattice: rerun with independent audit");
 int choose=-1,score=11;array<Base,10>best;
 for(int z=0;z<min(3,(int)cand.size());z++){int j=cand[z],live=0;array<Base,10>ch;for(int e=0;e<10;e++){ch[e]=add(M,row[masks[j][e]]);bool uniq=true;for(int t=0;t<e;t++)if(ch[t]==ch[e]){uniq=false;break;}if(uniq&&db.find(ch[e])==db.end()&&duplicated(ch[e])<0)live++;}
 if(live<score){score=live;choose=j;best=ch;}if(score==0)break;}
 nodes[k].type=1;nodes[k].key=choose;for(int i=0;i<10;i++){int child=solve(best[i]);nodes[k].c[i]=child;}return k;}
int main(int argc,char**argv){if(argc!=4)return 2;seconds=atoi(argv[1]);cap=atoi(argv[2]);t0=Clock::now();setup();try{solve(add(Base{},row[masks[0][0]]));ofstream out(string(argv[3])+"_certificate.json");out<<"{\"n\":5,\"nodes\":[";for(int k=0;k<nodes.size();k++){auto &v=nodes[k];if(k)out<<',';out<<"[[";for(int i=0;i<v.M.k;i++){if(i)out<<',';out<<'[';for(int j=0;j<D;j++){if(j)out<<',';out<<v.M.r[i][j];}out<<']';}out<<"],\""<<(v.type?"perm":"duplicate")<<"\","<<v.key;if(v.type){out<<",[";for(int j=0;j<10;j++){if(j)out<<',';out<<v.c[j];}out<<']';}out<<']';}out<<"]}";cout<<"generator complete (independent check still required), ";}catch(exception const&e){cout<<e.what()<<", ";}cout<<"states="<<states<<" seconds="<<chrono::duration<double>(Clock::now()-t0).count()<<endl;return 0;}
