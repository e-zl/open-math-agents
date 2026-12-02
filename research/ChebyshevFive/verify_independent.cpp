// Independent replay for the fixed range 5..2000. Build with Clang or GCC.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using I = __int128;
using L = std::int64_t;

L residue(I x, L m) {
    L r = static_cast<L>(x % m);
    return r < 0 ? r + m : r;
}

L inverse(L a, L m) {
    L r = m, s = residue(a, m);
    I v = 0, w = 1;
    while (s != 0) {
        L q = r / s;
        L nr = r % s;
        I nv = v - q * w;
        r = s; s = nr; v = w; w = nv;
    }
    assert(r == 1);
    return residue(v, m);
}

L root(I x) {
    assert(x >= 0);
    L h = static_cast<L>(std::sqrt(static_cast<long double>(x)));
    while (I(h)*h > x) --h;
    while (I(h+1)*(h+1) <= x) ++h;
    return h;
}

bool local(const L (&xs)[5], const L (&es)[5]) {
    for (int i = 0; i < 5; ++i) {
        L x = xs[i], e = es[i], plus = 1, minus = 1, cofactor = 1;
        for (int j = 0; j < 5; ++j) {
            plus = residue(I(plus)*xs[j], x-e);
            minus = residue(I(minus)*xs[j], x+e);
            if (j != i) cofactor = residue(I(cofactor)*xs[j], x);
        }
        if (plus != 1 || minus == 1 || cofactor != residue(e,x)) return false;
    }
    return true;
}

struct Counts { L prefixes = 0, pairs = 0, passing = 0; };

void check(L p,L s,L t,L a,L b,L c,Counts& count) {
    ++count.prefixes;
    L N = p*s*t, A = a*s*t+b*p*t+c*p*s;
    assert(A != 0);
    L U = std::min(N-1,(2*N+1)/std::abs(A));
    if (U <= t) return;
    L M = std::lcm(std::lcm(p-a,s-b),t-c);
    if (std::gcd(M,N) != 1) return;
    L V = std::min(N,1+root(I(N)*U+1));
    // Write W = h+M*k first, then recover k modulo N from A*W = 1 mod N.
    L h = inverse(N,M);
    L k = residue(I(residue(1-I(A)*h,N))*inverse(residue(I(A)*M,N),N),N);
    I W = h+I(M)*k, step = I(M)*N, lo = I(t+1)*(t+2), hi = I(U)*V;
    if (W < lo) W += ((lo-W+step-1)/step)*step;
    for (; W <= hi; W += step) {
        I T = (1-I(A)*W)/N;
        if (T > U+V || T < -U-V) continue;
        for (L d : {-1,1}) for (L e : {-1,1}) {
            I disc = T*T-4*d*e*W;
            if (disc < 0) continue;
            L q = root(disc);
            if (I(q)*q != disc) continue;
            for (L j : {-1,1}) {
                I twice = (T+j*q)*e;
                if (twice % 2 || twice <= 2*t || twice > 2*U) continue;
                L u = static_cast<L>(twice/2);
                I residual = d*(T-e*u);
                if (residual <= u || residual > V || I(u)*residual != W) continue;
                L v = static_cast<L>(residual);
                L factors[] = {p,s,t,u,v}, signs[] = {a,b,c,d,e};
                ++count.pairs;
                std::cout << "pair " << p << ' ' << s << ' ' << t << ' ' << u << ' ' << v << '\n';
                if (local(factors,signs)) ++count.passing;
            }
        }
    }
}

int main() {
    // s <= 4p+1, and t <= (3ps+1)/(s-p), maximized at s=p+2.
    constexpr int bound = 3*2000*2002/2+2;
    std::vector<bool> prime(bound+1, true);
    for (int i=2; i<=bound/i; ++i) if (prime[i])
        for (int j=i*i; j<=bound; j+=i) prime[j]=false;
    std::vector<int> ps;
    for (int x=2;x<=bound;++x) if (prime[x]) ps.push_back(x);
    Counts count;
    L choices = 0;
    for (auto pi=ps.begin()+2; *pi<=2000; ++pi) {
        L p=*pi;
        ++choices;
        for (auto si=pi+1; *si<=4*p+1; ++si) {
            L s=*si;
            for (L a : {-1,1}) for (L b : {-1,1}) {
                if ((s-b)%p==0) continue;
                L last=(3*p*s+1)/std::abs(a*s+b*p);
                assert(last<bound);
                for (auto ti=si+1; ti!=ps.end() && *ti<=last; ++ti)
                    for (L c : {-1,1}) check(p,s,*ti,a,b,c,count);
            }
        }
    }
    std::cout << choices << " first primes, " << count.prefixes << " signed prefixes, "
              << count.pairs << " reconstructed, " << count.passing << " passing\n";
    return choices==301 && count.prefixes==462776468 && count.pairs==1 && count.passing==0 ? 0 : 1;
}
