// How many stretches that must contain an error fit into 400 positions, with 64 free bits?
//
// Once the linear equations are solved, each position is an affine function of the free bits.
// A parity check is a set of positions whose linear parts cancel, and its value is the sum of
// their constants. After a wrong guess these functions are uniform.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <vector>

struct Affine { uint64_t linear; bool constant; };
using Positions = std::vector<int>;
const int LENGTH = 400, ELIMINATIONS = 400;

std::mt19937_64 rng(1);

// Takes positions one at a time. Each becomes a pivot, or forms a check with earlier pivots.
struct Elimination {
    struct Check { int position; uint64_t pivots; };
    struct Row { Affine sum; uint64_t pivots; } rows[64] = {};
    Positions pivots;
    std::vector<Check> checks[2];  // by value

    void take(int position, Affine f) {
        uint64_t used = 0;
        while (f.linear) {
            Row &row = rows[std::countr_zero(f.linear)];
            if (!row.pivots) {
                row = {f, used | 1ull << pivots.size()};
                pivots.push_back(position);
                return;
            }
            f = {f.linear ^ row.sum.linear, f.constant != row.sum.constant};
            used ^= row.pivots;
        }
        checks[f.constant].push_back({position, used});
    }
};

// Ends each stretch as soon as it contains a check with value 1.
int in_random_order(const std::vector<Affine> &all) {
    int stretches = 0;
    Elimination e;
    for (int i = 0; i < LENGTH; i++) {
        e.take(i, all[i]);
        if (!e.checks[1].empty()) {
            stretches++;
            e = {};
        }
    }
    return stretches;
}

// The lightest check with value 1 among the sums of two checks from many eliminations.
Positions light_check(const std::vector<Affine> &all, Positions unused) {
    Positions best = unused;
    for (int attempt = 0; attempt < ELIMINATIONS; attempt++) {
        for (size_t i = 1; i < unused.size(); i++) std::swap(unused[i], unused[rng() % (i + 1)]);
        Elimination e;
        for (int i : unused) e.take(i, all[i]);
        for (auto a : e.checks[0])
            for (auto b : e.checks[1])
                if (uint64_t sum = a.pivots ^ b.pivots; std::popcount(sum) + 2 < int(best.size())) {
                    best = {a.position, b.position};
                    for (; sum; sum &= sum - 1) best.push_back(e.pivots[std::countr_zero(sum)]);
                }
    }
    return best;
}

// Lays the supports of light checks side by side.
int in_fitted_order(const std::vector<Affine> &all) {
    Positions unused(all.size());
    std::iota(unused.begin(), unused.end(), 0);
    for (int stretches = 0;; stretches++) {
        for (int i : light_check(all, unused)) std::erase(unused, i);
        if (all.size() - unused.size() > LENGTH) return stretches;
    }
}

int main() {
    puts("positions to choose from  stretches: random order  fitted order");
    for (int choice : {480, 800, 2000}) {
        std::vector<Affine> all(choice);
        for (auto &f : all) f = {rng(), bool(rng() & 1)};
        printf("%24d%25d%14d\n", choice, in_random_order(all), in_fitted_order(all));
    }
}
