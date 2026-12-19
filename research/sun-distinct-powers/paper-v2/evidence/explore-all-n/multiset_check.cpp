// Exhaustive positive witnesses for arbitrary nonzero column MULTISETS mod 13.
// Standalone C++17; no group logs, libraries, or external solvers.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int p=13,k,lo=1;
uint64_t tested,visits;
int col[16],choice[16],img[16][16];
bool dfs(int level,unsigned rows,unsigned colors) {
  visits++;
  if(!rows) return true;
  if(level && col[level]==col[level-1]) { /* equal columns interchangeable; no pruning required */ }
  for(int i=0;i<k;i++) if((rows>>i&1) && !(colors>>img[level][i]&1)){
    choice[level]=i;
    if(dfs(level+1,rows^(1u<<i),colors|(1u<<img[level][i]))) return true;
  }
  return false;
}
void verify(){
 ++tested;
 for(int j=0;j<k;j++)for(int i=0;i<k;i++)img[j][i]=(lo+i)*col[j]%p;
 if(!dfs(0,(1u<<k)-1,0)){ cerr<<"NO WITNESS: p="<<p<<" k="<<k<<" lo="<<lo<<" cols:";for(int i=0;i<k;i++)cerr<<" "<<col[i];cerr<<"\n";exit(2); }
 unsigned usedrow=0,usedcolor=0;
 for(int j=0;j<k;j++){
   int i=choice[j],c=(lo+i)*col[j]%p;
   if(i<0||i>=k||(usedrow>>i&1)||(usedcolor>>c&1)) abort();
   usedrow|=1u<<i;usedcolor|=1u<<c;
 }
}
void enumerate(int j,int least){
 if(j==k){verify();return;}
 for(int a=least;a<p;a++){col[j]=a;enumerate(j+1,a);}
}
int main(int argc,char**argv){
 if(argc==4){p=stoi(argv[1]);k=stoi(argv[2]);lo=stoi(argv[3]);}
 else if(argc==1){k=9;} else return 1;
 if(p>31||k>15||k<1||lo<1||lo+k>p) return 1;
 // We call this only at primes: scaling a nonempty multiset by the inverse of
 // one member leaves a 1; sort. Repetitions (including many 1s) are retained.
 for(int a=2;a*a<=p;a++)if(p%a==0)return 1;
 col[0]=1;enumerate(1,1);
 uint64_t expected=1;for(int i=1;i<=k-1;i++)expected=expected*(p-2+i)/i;
 if(tested!=expected)abort();
 cout<<"p="<<p<<" rows="<<lo<<".."<<lo+k-1<<" all "<<tested<<" anchored multisets verified; "<<visits<<" DFS nodes\n";
}
