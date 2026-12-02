#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;

// Missing vector words are zero. A set bit records a previous use.
class Bits {
    std::vector<U> words;
public:
    bool contains(U i) const {
        return i / 64 < words.size() && (words[i / 64] & (U{1} << (i % 64)));
    }
    void insert(U i) {
        if (i / 64 >= words.size()) words.resize(i / 64 + 1);
        words[i / 64] |= U{1} << (i % 64);
    }
    U next_missing(U i) const {
        U word = i / 64;
        if (word >= words.size()) return i;
        U available = ~words[word] & (~U{0} << (i % 64));
        while (available == 0) {
            if (++word == words.size()) return word * 64;
            available = ~words[word];
        }
        return 64 * word + std::countr_zero(available);
    }
};

// At level j+1, a bit is set when its entire child word at level j is used.
// This skips large runs of occupied distance words in logarithmic time.
class DistanceIndex {
    std::array<std::vector<U>, 11> levels;
    U find_at(unsigned h, U i) const {
        const auto &words=levels[h];
        U word=i/64;
        if (word>=words.size()) return i;
        U mask=~words[word] & (~U{0} << (i%64));
        if (mask) return word*64+std::countr_zero(mask);
        U next=word+1;
        if (next>=words.size()) return next*64;
        if (words[next]==~U{0}) next=find_at(h+1,next);
        if (next>=words.size()) return next*64;
        return next*64+std::countr_zero(~words[next]);
    }
public:
    void insert(U i) {
        for (auto &words:levels) {
            const U q=i/64;
            if (q>=words.size()) words.resize(q+1);
            words[q] |= U{1} << (i%64);
            if (words[q]!=~U{0}) return;
            i=q;
        }
        throw std::overflow_error("distance index");
    }
    U next_missing(U i) const { return find_at(0,i); }
};

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) {
        std::cerr << "Usage: walk LAST_INDEX [OEIS_B_FILE | --binary]\n";
        return 2;
    }
    const U limit = std::stoull(argv[1]);
    // This bound keeps positions, differences and all additions within 64 bits
    // using the established bound a(n) <= n^2.
    if (limit > 3000000000ULL) throw std::out_of_range("last index");
    const bool binary = argc == 3 && std::string(argv[2]) == "--binary";
    Bits visited;
    DistanceIndex differences;
    visited.insert(0);
    U current = 0, least = 1, maximum = 0, digest = 0, reference_count = 0;
    U cover_time = 0, first_missing = 1, last_new = 0;
    std::ifstream reference;
    if (argc == 3 && !binary) {
        reference.open(argv[2]);
        if (!reference) throw std::runtime_error("could not open OEIS reference");
    }
    for (U n = 0; n <= limit; ++n) {
        if (argc == 3 && !binary && n <= 20000) {
            U index, expected;
            if (!(reference >> index >> expected) || index != n || expected != current)
                throw std::runtime_error("OEIS mismatch at " + std::to_string(n));
            ++reference_count;
        }
        digest = digest * 1000000007ULL + current;
        maximum = std::max(maximum, current);
        if (current == first_missing) {
            last_new = current;
            cover_time = n;
            first_missing = visited.next_missing(first_missing);
        }
        if (binary) {
            char bytes[8];
            for (int i=0; i<8; ++i) bytes[i] = static_cast<char>(current >> (8*i));
            std::cout.write(bytes, 8);
        } else if (n == limit || n == 20000 || n == 3000000 || n == 1000000 ||
            n == 10000000 || n == 100000000 || n == 1000000000 || n == 1500000000 || n == 2000000000)
            std::cout << n << ' ' << current << ' ' << first_missing << ' ' << last_new
                      << ' ' << cover_time << ' ' << maximum << ' ' << digest << std::endl;
        if (n == limit) break;
        for (U d = least;; d = differences.next_missing(d + 1)) {
            if (d < current && !visited.contains(current - d)) current -= d;
            else if (!visited.contains(current + d)) current += d;
            else continue;
            visited.insert(current);
            differences.insert(d);
            if (d == least) least = differences.next_missing(d + 1);
            break;
        }
    }
    if (argc == 3 && !binary) std::cerr << "OEIS terms matched: " << reference_count << '\n';
}
