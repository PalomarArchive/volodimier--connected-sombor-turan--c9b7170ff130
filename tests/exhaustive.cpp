// Exhaustive checks for the connected-set score on labelled graphs of order 3..7.
// Compile with a C++17 compiler supporting __int128, e.g. GCC.
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <utility>
#include <vector>

using Integer = std::int64_t;
using Wide = __int128_t;
constexpr Integer unit = 1'000'000'000'000;
constexpr int max_n = 7;

struct Interval {
    Integer lo = 0, hi = 0;
    void add(Interval b) { lo += b.lo; hi += b.hi; }
};

// Each exact weight times unit lies between the returned integers.
// The largest radicand possible is 7 * 6^2 = 252.
Interval root(int i) {
    Integer l = 0, h = 17 * unit;
    Wide val = Wide(i) * unit * unit;
    while (l + 1 < h) {
        Integer m = (l + h) / 2;
        if (Wide(m) * m <= val) l = m;
        else h = m;
    }
    assert(Wide(l) * l <= val && Wide(h) * h > val);
    return {l, Wide(l) * l == val ? l : h};
}

using Graph = std::array<int, max_n>;  // open neighbourhoods as bit sets
struct Result {
    std::array<Interval, max_n + 1> score{};
    int edges = 0, omega = 0, triangles = 0, degree_squares = 0;
};
Interval sq[253];
int count(int bits) { return __builtin_popcount(bits); }
int first(int bits) { return __builtin_ctz(bits); }  // requires bits != 0
int choose(int n, int k) {
    int a = 1;
    for (int i = 1; i <= k; ++i) a = a * (n - i + 1) / i;
    return a;
}

Result evaluate(const Graph& adj, int n) {
    Result out;
    int square[max_n]{};
    bool clique[1 << max_n]{true};  // only the empty set is marked initially
    for (int i = 0; i < n; ++i) {
        int d = count(adj[i]);
        out.edges += d;
        square[i] = d * d;
        out.degree_squares += square[i];
    }
    out.edges /= 2;
    for (int s = 1; s < (1 << n); ++s) {
        int i = first(s), rest = s & (s - 1), k = count(s);
        clique[s] = clique[rest] && (rest & adj[i]) == rest;
        if (clique[s]) {
            out.omega = std::max(out.omega, k);
            if (k == 3) ++out.triangles;
        }
        if (k < 2) continue;
        // Visit the induced component of the lowest vertex. Degrees stay global.
        int seen = 1 << i, stack = seen, sum = 0;
        while (stack) {
            int v = first(stack);
            stack &= stack - 1;
            sum += square[v];
            int next = (adj[v] & s) & ~seen;
            stack |= next;
            seen |= next;
        }
        if (seen == s) out.score[k].add(sq[sum]);
    }
    return out;
}

void check_balanced(const Graph& adj, int n, int r) {
    for (int i = 0; i < n; ++i) {
        int size = n - count(adj[i]);
        assert(size == n / r || size == (n + r - 1) / r);
        for (int j = 0; j < n; ++j)
            if (!(adj[i] & (1 << j))) assert(adj[i] == adj[j]);
    }
}

int main() {
    for (int i = 0; i <= 252; ++i) sq[i] = root(i);
    Integer graphs = 0, cases = 0, others = 0;
    for (int n = 3; n <= max_n; ++n) {
        std::vector<std::pair<int,int>> pairs;
        for (int x = 0; x < n; ++x)
            for (int y = 0; y < x; ++y) pairs.emplace_back(x, y);

        Result best[max_n + 1]{};
        for (int r = 2; r <= n; ++r) {
            Graph b{};
            for (int x = 0; x < n; ++x)
                for (int y = 0; y < n; ++y)
                    if (x % r != y % r) b[x] |= 1 << y;
            best[r] = evaluate(b, n);
            assert(best[r].omega == r);
        }
        Graph adj{};
        Integer before = cases;
        for (unsigned step = 0; step < (1u << pairs.size()); ++step) {
            // Consecutive binary-reflected Gray codes toggle edge ctz(step).
            if (step) {
                auto [x,y] = pairs[first(step)];
                adj[x] ^= 1 << y;
                adj[y] ^= 1 << x;
            }
            ++graphs;
            auto g = evaluate(adj, n);
            for (int r = std::max(2, g.omega); r <= n; ++r) {
                const auto& b = best[r];
                int t = b.edges - g.edges;
                assert(t >= 0);
                if (!t) check_balanced(adj, n, r);
                if (r >= 3) assert(12 * (b.triangles - g.triangles) >= n * t);
                assert(4 * (b.degree_squares - g.degree_squares)
                       >= (r == 2 ? 4 : 5) * n * t);
                for (int k = 2; k <= n; ++k) {
                    ++cases;
                    auto f = g.score[k], top = b.score[k];
                    if (!t) {
                        assert(top.lo == f.lo && top.hi == f.hi);
                        continue;
                    }
                    ++others;
                    // Round the difference down and the claimed lower bound up.
                    Wide lhs = Wide(top.lo - f.hi) * 2 * (n - 1);
                    Wide rhs = Wide(sq[k].hi) * choose(n,k) * t;
                    if (lhs < rhs) {
                        std::printf("FAIL n=%d r=%d k=%d Gray-step=%u t=%d\n", n,r,k,step,t);
                        return 1;
                    }
                }
            }
        }
        std::printf("order %d: %lld cases\n", n, (long long)(cases - before));
    }
    assert(graphs == 2131016 && cases == 60515692 && others == 60512848);
    std::printf("PASS %lld graphs, %lld triples of (G,r,k), %lld cases with positive edge deficit\n",
                (long long)graphs, (long long)cases, (long long)others);
}
