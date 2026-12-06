#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using T=array<int,3>;
int mov[21][128], ok[128][128];
vector<int> rows; set<T> tests;
void add(int x,int y,int z){
 T a{x,y,z},best{128,128,128};
 for(auto &m:mov){T b{m[x],m[y],m[z]};sort(b.begin(),b.end());best=min(best,b);}
 tests.insert(best);
}
bool good[21][21][21];
long long checked[7];
void search(vector<int>& v,int start){
 checked[v.size()]++;
 if(v.size()==6){cerr<<"six-row obstruction\n";exit(2);}
 for(int i=start;i<21;i++){
 bool hit=false;
 for(int a=0;a<(int)v.size();a++)for(int b=a+1;b<(int)v.size();b++)hit|=good[v[a]][v[b]][i];
 if(!hit){v.push_back(i);search(v,i);v.pop_back();}
 }
}
int main(){
 int k=0;for(int a:{1,2,4})for(int b=0;b<7;b++,k++)for(int s=0;s<128;s++)for(int i=0;i<7;i++)if(s>>i&1)mov[k][s]|=1<<((a*i+b)%7);
 for(int s=1;s<128;s++){if(__builtin_popcount(s)==5)rows.push_back(s);for(int z=1;z<128;z++)for(int h=0;h<21;h++)if((mov[h][z]&s)==mov[h][z])ok[s][z]|=1<<h;}
 for(int x=1;x<128;x++)for(int y=1;y<128;y++)for(int z=y;z<128;z++){
 int a=__builtin_popcount(x),b=__builtin_popcount(y),c=__builtin_popcount(z);
 if(a+b+c<=5 || (y==z && a+b<=4))add(x,y,z);
 }
 int hits=0;for(int a=0;a<21;a++)for(int b=a;b<21;b++)for(int c=b;c<21;c++){
 bool win=true;for(auto t:tests){bool pass=false;do{pass|=(ok[rows[a]][t[0]]&ok[rows[b]][t[1]]&ok[rows[c]][t[2]])!=0;}while(!pass&&next_permutation(t.begin(),t.end()));if(!pass){win=false;break;}}
 good[a][b][c]=win;hits+=win;}
 cout<<"patterns "<<tests.size()<<" universal triples "<<hits<<endl;
 vector<int> v;search(v,0);for(auto n:checked)cout<<n<<" ";cout<<endl;
}
