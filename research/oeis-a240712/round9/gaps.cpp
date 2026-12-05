// Enumerate maximal runs of at least 234 rejected anchors through 17.
// Each CSV record (n,left,right) describes the open interval (left,right).
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdlib>
#include <algorithm>
using Word = uint64_t;
constexpr int P=510510, L=234;
int main(int argc,char** argv) {
    const bool emit=argc==2 && std::string(argv[1])=="--csv";
    std::vector<Word> anchor((P+63)/64), reflected((2*P+128)/64+1);
    auto unit=[](int v){return std::gcd(v,P)==1;};
    for(int x=0;x<P;++x){
        if(unit(x)&&unit(x+6)) anchor[x/64]|=Word(1)<<(x%64);
        bool ok=false;
        for(int j=0;j<4;++j) if(unit(-x-6*j)&&unit(12-x-6*j)) ok=true;
        if(ok) for(int k:{x,x+P}) reflected[k/64]|=Word(1)<<(k%64);
    }
    long long empty=0,runs=0;
    int best=0,bn=0,bl=0,br=0;
    if(emit) std::cout<<"n,left,right\n";
    for(int n=0;n<P/2;++n){
        int first=-1,last=-1, offset=P-2*n;
        auto gap=[&](int a,int b){
            if(b-a<=L) return;
            empty+=b-a-L; ++runs;
            if(emit) std::cout<<n<<','<<a<<','<<b<<'\n';
            if(b-a>best){best=b-a;bn=n;bl=a;br=b;}
        };
        int shift=offset%64;
        for(size_t i=0;i<anchor.size();++i){
            size_t k=offset/64+i;
            Word v=reflected[k]>>shift;
            if(shift) v|=reflected[k+1]<<(64-shift);
            v &= anchor[i];
            if(!v) continue;
            int lo=64*i+std::countr_zero(v), hi=64*i+63-std::countl_zero(v);
            if(first<0) first=lo; else gap(last,lo);
            last=hi; // Internal gaps in this word have length <64.
        }
        if(first<0) return EXIT_FAILURE;
        gap(last,first+P);
    }
    std::cerr<<"empty windows "<<empty<<", maximal runs "<<runs<<", sharp length "<<best
             <<", extremal (n,left,right) "<<bn<<' '<<bl<<' '<<br<<'\n';
}
