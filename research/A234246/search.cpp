#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const int limit = std::stoi(argv[1]);
    if (limit < 101 || limit > 10000000) return 2;
    std::vector<int> phi(limit + 1);
    std::iota(phi.begin(), phi.end(), 0);
    for (int p = 2; p <= limit; ++p) {
        if (phi[p] != p) continue;
        for (int n = p; n <= limit; n += p) phi[n] -= phi[n] / p;
    }
    std::vector<bool> pronic(limit + 1);
    for (int m = 0; std::int64_t(m)*(m+1) <= limit; ++m) pronic[m*(m+1)] = true;
    std::ofstream out(argv[2],std::ios::binary);
    std::uint32_t peak=0;
    int last_record=0, failed=0;
    for (int n=101; n<=limit; ++n) {
        std::uint32_t k=1;
        while (k <= unsigned(n/2) && !pronic[phi[k]+phi[n-k]]) ++k;
        if (k > unsigned(n/2)) { k=0; ++failed; std::cout << "Missing " << n << '\n'; }
        if (k>peak) { peak=k; last_record=n; }
        const unsigned char bytes[4] = {
            static_cast<unsigned char>(k), static_cast<unsigned char>(k >> 8),
            static_cast<unsigned char>(k >> 16), static_cast<unsigned char>(k >> 24)
        };
        out.write(reinterpret_cast<const char*>(bytes), sizeof(bytes));
    }
    out.close();
    std::cout << "Through " << limit << ", missing " << failed << ", largest least k " << peak << " at " << last_record << '\n';
    return out.fail() ? 2 : failed != 0;
}
