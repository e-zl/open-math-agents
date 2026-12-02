#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using U = std::uint32_t;
using W = std::uint64_t;
int main(int argc, char** argv) {
    if (argc!=4) throw std::runtime_error("search LAST_N OEIS_TABLE WITNESSES");
    auto requested=std::stoull(argv[1]);
    if(requested<10000 || requested>10000000) throw std::out_of_range("LAST_N");
    U last=requested, bound=std::max(100000000u,32*last);
    std::vector<bool> composite(bound+1);
    composite[0]=composite[1]=true;
    for (U d=2;W(d)*d<=bound;++d) if(!composite[d])
        for (U j=d*d;j<=bound;j+=d) composite[j]=true;
    std::vector<U> primes;
    for(U n=2;n<=last;++n) if(!composite[n]) primes.push_back(n);
    auto prime=[&](W q){
        if(q<=bound) return !bool(composite[q]);
        for(U d:primes){
            if(W(d)*d>q) return true;
            if(q%d==0) return false;
        }
        throw std::runtime_error("prime table exhausted");
    };
    std::ifstream ref(argv[2]);
    std::ofstream output(argv[3],std::ios::binary);
    if(!ref || !output) throw std::runtime_error("open files");
    U max_p=0,max_n=0;
    for(U n=1;n<=last;++n){
        U least=0,count=0;
        for(U p:primes){
            if(p>n) break;
            if(prime(W(p-1)*n+1)){
                if(!least) least=p;
                ++count;
                if(n>10000) break;
            }
        }
        if(n<=10000){
            U index,expected;
            if(!(ref>>index>>expected) || index!=n || count!=expected) throw std::runtime_error("OEIS mismatch at "+std::to_string(n));
        }
        if(n==1) continue;
        if(!least) throw std::runtime_error("no witness at "+std::to_string(n));
        if(least>max_p){max_p=least;max_n=n;}
        for(U s=0;s<32;s+=8) output.put(static_cast<char>((least>>s)&255));
    }
    output.close();
    if(!output) throw std::runtime_error("write failed");
    std::cout<<"10000 exact OEIS counts matched; witnesses 2.."<<last<<"; maximum least prime "<<max_p<<" first at "<<max_n<<'\n';
}
