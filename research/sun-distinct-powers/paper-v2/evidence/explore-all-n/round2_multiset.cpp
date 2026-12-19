// Exact round-2 normalized multiset verifier. C++17, no external library.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
int p,k,Q;
int gapv[20], cols[20], chosen[20], logs_[80], exps[80];
int product_[20][20];
uint64_t visits,donecount,cutprefix;
bool match(int h, uint32_t rr, uint64_t cc) {
    ++visits;
    if(h==k) return true;
    uint32_t allow=rr;
    if(h && cols[h]==cols[h-1]) allow&=~((2u<<chosen[h-1])-1);
    while(allow) {
        uint32_t bit=allow&-allow;allow-=bit;
        int i=__builtin_ctz(bit);
        uint64_t z=1ull<<product_[h][i];
        if((cc&z)==0) {
            chosen[h]=i;
            if(match(h+1,rr^bit,cc|z))return true;
        }
    }
    return false;
}
void check_multiset() {
    ++donecount;
    int a=0;
    for(int j=0;j<k;j++) { cols[j]=exps[a%Q];a+=gapv[j]; }
    sort(cols,cols+k);
    for(int h=0;h<k;h++) for (int i=0;i<k;i++) product_[h][i]=cols[h]*(i+1)%p;
    if(!match(0,(1u<<k)-1,0)) {
        cerr<<"NO multiset witness for k="<<k<<" p="<<p<<" :";
        for(int j=0;j<k;j++)cerr<<" "<<cols[j];
        cerr<<"\n";exit(2);
    }
    uint32_t r=0;uint64_t c=0;
    for(int j=0;j<k;j++) {
        int i=chosen[j];if(i<0||i>=k)abort();
        uint32_t b=1u<<i;uint64_t z=1ull<<(cols[j]*(i+1)%p);
        if((r&b)||(c&z))abort();
        r|=b;c|=z;
    }
}
// If a suffix of the current prefix is strictly smaller than the corresponding
// beginning, that rotation stays smaller for every completion. This is only
// a safe pruning; a full candidate gets an independent cyclic comparison.
bool prefix_ok(int right) {
    for(int j=1;j<=right;j++) {
        for(int h=0;h+j<=right;h++) {
            if(gapv[j+h]<gapv[h]) return false;
            if(gapv[j+h]>gapv[h]) break;
        }
    }
    return true;
}
bool cyclic_ok() {
    for(int j=1;j<k;j++) {
        for(int h=0;h<k;h++) {
            if(gapv[(j+h)%k]<gapv[h])return false;
            if(gapv[(j+h)%k]>gapv[h])break;
        }
    }
    return true;
}
void enumerate(int j,int sum) {
    if(j==k) { if(!sum && cyclic_ok())check_multiset();return; }
    int low=j?gapv[0]:0, high=j?sum-(k-j-1)*gapv[0]:sum/k;
    if(j+1==k)low=sum;
    for(int a=low;a<=high;a++){
        gapv[j]=a;
        if(prefix_ok(j))enumerate(j+1,sum-a);
        else ++cutprefix;
    }
}
uint64_t binom(int a,int b){
    uint64_t c=1;
    for(int i=1;i<=b;i++) c=c*(a-i+1)/i;
    return c;
}
int phi(int j){int n=0;for(int i=1;i<=j;i++) n+=gcd(i,j)==1;return n;}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    p=stoi(argv[1]);k=stoi(argv[2]);Q=p-1;
    if(k>=p||p>61||k>15||k<2)return 1;
    for(int t=2;t*t<=p;t++)if(p%t==0)return 1;
    int g=2;
    for(;g<p;g++){
        int a=1,n=0;do{exps[n]=a;logs_[a]=n;n++;a=a*g%p;}while(a!=1);
        if(n==Q)break;
    }
    if(g==p)return 1;
    enumerate(0,Q);
    uint64_t target=0;
    for(int j=1;j<=k;j++)if(k%j==0&&Q%j==0)target+=uint64_t(phi(j))*binom(Q/j+k/j-1,k/j-1);
    assert(target%k==0);if(donecount!=target/(unsigned)k)abort();
    cout<<"p="<<p<<" k="<<k<<" canonical multiset orbits "<<donecount<<"; DFS nodes "<<visits<<"; pruned prefixes "<<cutprefix<<" PASS"<<endl;
}
