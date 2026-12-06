// Compare signed gap-pair reflection rules on two disjoint intervals.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
const int cap=4096;
const array<int,4> shifts={-12,-6,6,12};
vector<char> prime;
vector<int> small;
struct Profile {int k,l;};
Profile profile(int T,int h,int b,int paid,bool oriented){
  int first=0;
  for(int r:small){
    if(r<=paid || (T+h)%r==0 || (oriented && (T+h+b)%r==0))continue;
    if(first)return {first,r};
    first=r;
  }
  throw 1;
}
int bound(Profile s,int mode){
  if(mode==1)return s.k*s.k;
  if(mode==2)return s.k*s.l;
  return s.k*s.k*s.k;
}
bool triangular(int y,int k,int paid){
  if(y<2)return false;
  for(int r:small){
    if(r*r>y)break;
    if(y%r==0 && (r<=paid || r>=k))return false;
  }
  return true;
}
int main(){
  prime.assign(2200101,1);prime[0]=prime[1]=0;
  for(int r=2;r*r<int(prime.size());++r)if(prime[r])
    for(int x=r*r;x<int(prime.size());x+=r)prime[x]=0;
  for(int r=2;r<=257;++r)if(prime[r])small.push_back(r);
  ofstream out("round70/orient.csv");
  out<<"T,mode,same_center,shifted_center,mixed,pure_mixed,first_lower\n";
  for(int start:{200002,2100002})for(int T=start;T<start+20000;T+=2){
    for(int mode=0;mode<6;++mode){
      int paid=mode==4?3:mode==5?5:1;
      bool central=false,shifted=false,mixed=false,pure=false;
      int least=cap+1;
      for(int a:shifts)for(int b:shifts){
        auto left=profile(T,0,b,paid,mode!=0);
        // In scalar mode reflect each low slot against the same center T:
        // usable unshifted wheel for a lower point only if its own mirror is prime.
        // Restrict that baseline to opposite, equal gaps.
        if(mode==0 && b!=-a)continue;
        auto right=mode==0?left:profile(T,a,b,paid,true);
        int high=min({cap,cap-a,bound(left,mode)-1,bound(right,mode)-1-a});
        for(int x=max(2,2-a);x<=high;++x){
          int q=T-x;
          if(!prime[q]||!prime[q+b])continue;
          // Hard factors are tested explicitly. All smaller unpaid divisors of
          // the two low entries are excluded by the indicated prime mirrors.
          bool lp=triangular(x,left.k,paid),rp=triangular(x+a,right.k,paid);
          assert(lp==bool(prime[x]) && rp==bool(prime[x+a]));
          if(!lp||!rp)continue;
          least=min(least,x);
          if(b==-a){central=true;break;}
          if(b==a){shifted=true;break;}
          mixed=true;
          int e=abs(b),f=abs(a);
          bool exclusive=(x<e||!prime[x-e])&&!prime[x+e]&&!prime[q-f]&&!prime[q+f];
          if(exclusive){pure=true;break;}
        }
      }
      out<<T<<','<<mode<<','<<central<<','<<shifted<<','<<mixed<<','<<pure<<','<<(least>cap?0:least)<<'\n';
    }
  }
}
