#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using U = std::uint32_t;
using Wide = std::uint64_t;

// Return a prime table containing at least the first count primes. The
// size check, rather than an estimate for the nth prime, controls the loop.
std::vector<U> prime_table(U count) {
    for (U bound = 10 * count; ; bound *= 2) {
        std::vector<bool> composite(bound + 1);
        for (U i = 2; Wide(i)*i <= bound; ++i)
            if (!composite[i])
                for (U j = i*i; j <= bound; j += i) composite[j] = true;
        std::vector<U> primes;
        for (U i = 2; i <= bound; ++i)
            if (!composite[i]) primes.push_back(i);
        if (primes.size() >= count) return primes;
    }
}

bool is_prime(Wide x, const std::vector<U>& primes) {
    if (x < 2) return false;
    for (U d : primes) {
        if (Wide(d)*d > x) return true;
        if (x % d == 0) return false;
    }
    throw std::logic_error("insufficient prime table");
}

int main(int argc, char** argv) {
    if (argc != 4) throw std::runtime_error("search LAST_N OEIS_TABLE WITNESSES");
    const auto limit = std::stoull(argv[1]);
    if (limit < 10000 || limit > 50000000) throw std::out_of_range("LAST_N");
    const U last = static_cast<U>(limit);
    std::vector<U> phi(last + 1);
    std::iota(phi.begin(), phi.end(), 0u);
    for (U d = 2; d <= last; ++d)
        if (phi[d] == d)
            for (U i = d; i <= last; i += d) phi[i] -= phi[i]/d;
    auto primes = prime_table(last);
    std::vector<bool> good(last+1);
    for (U p : primes) {
        if (p > last) break;
        const U nth = primes[p-1];
        const Wide product = Wide(p)*(p+1);
        good[p] = product >= nth && is_prime(Wide(nth)-p+1, primes) && is_prime(product-nth, primes);
    }
    std::ifstream ref(argv[2]);
    std::ofstream cert(argv[3], std::ios::binary);
    if (!ref || !cert) throw std::runtime_error("open input or output");
    U max_k = 0, max_n = 0;
    for (U n = 1; n <= last; ++n) {
        U first = 0, count = 0;
        for (U k = 1; k+2 < n; ++k) {
            U p = phi[k] + phi[n-k]/2 + 1;
            if (good[p]) {
                if (!first) first = k;
                ++count;
                if (n > 10000) break;
            }
        }
        if (n <= 10000) {
            U index, expected;
            if (!(ref >> index >> expected) || index != n || count != expected)
                throw std::runtime_error("OEIS mismatch at " + std::to_string(n));
        }
        if (n <= 84) continue;
        if (!first) throw std::runtime_error("zero representations at " + std::to_string(n));
        if (first > max_k) { max_k = first; max_n = n; }
        for (U shift = 0; shift < 32; shift += 8) cert.put(static_cast<char>((first >> shift) & 255));
    }
    cert.close();
    if (!cert) throw std::runtime_error("writing witnesses");
    std::cout << "OEIS counts matched 1..10000; witnesses 85.." << last
              << "; largest first k " << max_k << " at n " << max_n << '\n';
}
