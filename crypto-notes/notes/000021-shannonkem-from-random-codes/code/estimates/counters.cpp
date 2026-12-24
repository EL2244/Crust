// The algebraic attack in degrees 2 and 3, run on small random instances (length below 64).
//
// The variables are y(i, c) = "at least c of the first i positions are errors". Number the
// errors from left to right, and let z_c be the number of zeros before error c. Then
// y(i, c) says that z_c <= i - c. A product of variables is a nondecreasing list of upper
// bounds on z_1, ..., z_t, and two products multiply by taking minima. These monomials
// are a basis of the functions on words of weight t, so every relation between the
// variables is built in.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <random>
#include <tuple>
#include <vector>

using Monomial = std::vector<int>;
using Poly = std::vector<uint64_t>;  // a bit for each monomial, lowest degree first
using Positions = std::vector<int>;
struct Check { uint64_t support; bool value; };
struct Count { int positions, errors; };  // so many errors among the first positions

std::mt19937_64 rng;

void flip(Poly &p, int i) { p[i / 64] ^= 1ull << i % 64; }
bool has(const Poly &p, int i) { return p[i / 64] >> i % 64 & 1; }
void add(Poly &p, const Poly &q) {
    uint64_t *__restrict to = p.data();
    for (size_t i = 0, size = q.size(); i < size; i++) to[i] ^= q[i];
}

// The polynomials of degree at most d on words of length n and weight t.
struct Ring {
    int d, n, t, words;
    std::vector<Monomial> monomials;
    std::vector<int> degree;
    std::map<Monomial, int> numbers;
    std::vector<std::vector<int>> times;  // for monomials whose degrees add up to at most d

    Monomial at_most(int c, int zeros) const {
        Monomial m(t, n - t);
        std::fill_n(m.begin(), c, std::min(zeros, n - t));
        return m;
    }

    int number(const Monomial &m, int its_degree) {
        auto [entry, is_new] = numbers.try_emplace(m, monomials.size());
        if (is_new) {
            monomials.push_back(m);
            degree.push_back(its_degree);
        }
        return entry->second;
    }

    Ring(int d, int n, int t) : d(d), n(n), t(t) {
        number(at_most(0, 0), 0);  // the constant 1
        for (int c = 1; c <= t; c++)
            for (int zeros = 0; zeros < n - t; zeros++) number(at_most(c, zeros), 1);
        auto product = [&](size_t a, size_t b) {
            Monomial m = monomials[a];
            for (int c = 0; c < t; c++) m[c] = std::min(m[c], monomials[b][c]);
            return number(m, degree[a] + degree[b]);
        };
        for (size_t a = 1, linear = monomials.size(); a < monomials.size() && degree[a] < d; a++)
            for (size_t b = 1; b < linear; b++) product(a, b);
        times.resize(std::ranges::lower_bound(degree, d) - degree.begin());
        for (size_t a = 1; a < times.size(); a++)
            for (size_t b = 0; b < times.size() && degree[a] + degree[b] <= d; b++) times[a].push_back(product(a, b));
        words = monomials.size() / 64 + 1;
    }

    void add_variable(Poly &p, int i, int c) const {
        if (c <= std::min(i, t)) flip(p, numbers.at(at_most(c, i - c)));
    }

    // Multiplies the equations by monomials up to degree d, eliminates, and does the same with
    // each equation whose degree has fallen. The system is solved when only as many monomials
    // remain independent as it has solutions.
    bool solves(const std::vector<Check> &checks, const Positions &order, const std::vector<Count> &counts,
                int solutions) const {
        std::vector<Poly> pivots(monomials.size());
        std::map<int, Poly> waiting;  // by leading monomial
        int independent = monomials.size();
        auto insert = [&](Poly p, int expected_degree) {
            for (int w = words - 1; w >= 0; w--)
                while (p[w]) {
                    int lead = 64 * w + std::bit_width(p[w]) - 1;
                    if (pivots[lead].empty()) {
                        pivots[lead].assign(p.begin(), p.begin() + w + 1);
                        if (degree[lead] < expected_degree) waiting[lead] = p;
                        independent--;
                        return;
                    }
                    add(p, pivots[lead]);
                }
        };
        for (auto [support, value] : checks) {
            Poly p(words);
            p[0] = value;
            for (int i = 0; i < n; i++)  // a bit is the change in the sum of y(i, c) over c
                if (support >> order[i] & 1)
                    for (int c = 1; c <= t; c++)
                        for (int j : {i, i + 1}) add_variable(p, j, c);
            insert(p, d);
        }
        for (auto [i, errors] : counts)
            for (int c = 1; c <= t; c++) {
                Poly p(words);
                p[0] = c <= errors;
                add_variable(p, i, c);
                insert(p, d);
            }
        while (!waiting.empty() && independent > solutions) {
            auto [lead, p] = *waiting.begin();
            waiting.erase(waiting.begin());
            for (size_t a = 1; a < times.size() && degree[a] + degree[lead] <= d && independent > solutions; a++) {
                Poly product(words);
                for (int b = 0; b <= lead; b++)
                    if (has(p, b)) flip(product, times[a][b]);
                insert(product, degree[a] + degree[lead]);
            }
        }
        return independent == solutions;
    }
};

Positions shuffled(int n, uint64_t without = 0) {
    Positions all;
    for (int i = 0; i < n; i++)
        if (!(without >> i & 1)) {
            all.push_back(i);
            std::swap(all.back(), all[rng() % all.size()]);
        }
    return all;
}

// Gauss-Jordan elimination on these positions. Returns the number of pivots, which come first.
int eliminate(std::vector<Check> &checks, const Positions &positions) {
    auto next = checks.begin();
    for (int i : positions) {
        auto pivot = std::find_if(next, checks.end(), [&](Check c) { return c.support >> i & 1; });
        if (pivot == checks.end()) continue;
        std::swap(*pivot, *next);
        for (auto &c : checks)
            if (&c != &*next && c.support >> i & 1) c = {c.support ^ next->support, c.value != next->value};
        next++;
    }
    return next - checks.begin();
}

// Lays the supports of light checks with value 1 side by side.
Positions fitted_order(int n, std::vector<Check> checks) {
    Positions order;
    for (uint64_t used = 0; int(order.size()) < n;) {
        uint64_t lightest = ~used;  // all that is left, if there is no such check
        for (int attempt = 0; attempt < 30; attempt++) {
            eliminate(checks, shuffled(n, used));
            for (auto [support, value] : checks)
                if (value && std::popcount(support) < std::popcount(lightest)) lightest = support;
        }
        Positions stretch = shuffled(n, ~lightest);
        order.insert(order.end(), stretch.begin(), stretch.end());
        used |= lightest;
        checks.erase(checks.begin(), checks.begin() + eliminate(checks, stretch));
    }
    return order;
}

int errors_among_first(uint64_t word, int positions) { return std::popcount(word << (64 - positions)); }

// Goes through all words that satisfy the checks, and counts those with the right numbers of errors.
int count_solutions(int n, int t, const std::vector<Check> &checks, const std::vector<Count> &counts, uint64_t word) {
    std::vector<uint64_t> kernel;
    for (int i = 0; i < n; i++) kernel.push_back(1ull << i);
    for (Check check : checks) {
        auto violates = [&](uint64_t v) { return std::popcount(v & check.support) % 2; };
        uint64_t pivot = *std::ranges::find_if(kernel, violates);
        for (auto &v : kernel)
            if (violates(v)) v ^= pivot;
        std::erase(kernel, 0);
    }
    int solutions = 0;
    for (uint64_t i = 0; i < 1ull << kernel.size(); i++) {
        if (i) word ^= kernel[std::countr_zero(i)];
        solutions += std::popcount(word) == t &&
                     std::ranges::all_of(counts, [&](Count c) { return errors_among_first(word, c.positions) == c.errors; });
    }
    return solutions;
}

enum Variant { RandomOrder, FittedOrder, CountsGiven };

bool solves_random_instance(const Ring &ring, int free_bits, Variant variant) {
    int n = ring.n;
    uint64_t errors = 0;
    Positions order = shuffled(n);
    for (int c = 0; c < ring.t; c++) errors |= 1ull << order[c];
    std::vector<Check> checks(n - free_bits);
    do {
        for (auto &[support, value] : checks) {
            support = rng() >> (64 - n);
            value = std::popcount(support & errors) % 2;
        }
    } while (eliminate(checks, shuffled(n)) < n - free_bits);

    std::ranges::sort(order);  // as good as a random order, since the instance is random
    if (variant == FittedOrder) order = fitted_order(n, checks);
    std::vector<Count> counts;
    if (variant == CountsGiven)
        for (int i : {n / 3, 2 * n / 3}) counts.push_back({i, errors_among_first(errors, i)});
    return ring.solves(checks, order, counts, count_solutions(n, ring.t, checks, counts, errors));
}

// The number of free bits up to which three of five instances are solved, searched from a first guess.
int reach(const Ring &ring, Variant variant, int free_bits) {
    auto solves_most = [&](int k) {
        int solved = 0, failed = 0;
        while (solved < 3 && failed < 3) (solves_random_instance(ring, k, variant) ? solved : failed)++;
        return solved == 3;
    };
    if (solves_most(free_bits))
        while (free_bits + 1 < ring.n && solves_most(free_bits + 1)) free_bits++;
    else
        do free_bits--;
        while (!solves_most(free_bits));
    return free_bits;
}

int main() {
    puts("degree  length  errors  predicted  random order  fitted order  counts given");
    for (auto [d, n, t] : {std::tuple{2, 40, 5}, {2, 45, 6}, {2, 48, 7}, {3, 20, 6}, {3, 22, 7}, {3, 21, 8}}) {
        rng.seed(1);
        Ring ring(d, n, t);
        int predicted = (2 * d - 3) * n / (t - 1);
        printf("%6d%8d%8d%11d", d, n, t, predicted);
        for (Variant variant : {RandomOrder, FittedOrder, CountsGiven}) {
            printf("%14d", reach(ring, variant, predicted));
            fflush(stdout);
        }
        puts("");
    }
}
