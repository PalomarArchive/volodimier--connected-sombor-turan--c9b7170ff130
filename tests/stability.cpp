// Independent finite check of the structural stability statements.
// Compile with g++ -O3 -std=c++17 -Wall -Wextra -Werror tests/stability.cpp
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

namespace {
constexpr int max_n = 7;  // 21 unordered vertex pairs fit in one mask
using Mask = std::uint32_t;
using List = std::vector<Mask>;
using Classes = std::array<List, max_n + 1>;

int count(Mask mask) { return __builtin_popcount(mask); }

Mask edge(int i, int j) {  // i > j
    return Mask(1) << (i * (i - 1) / 2 + j);
}

void require(bool ok, const char* message, int n, int r, Mask g) {
    if (!ok) {
        std::fprintf(stderr, "FAIL %s: n=%d r=%d mask=%u\n", message, n, r, g);
        std::exit(1);
    }
}

struct Partitions {
    Classes balanced, other;
    std::array<int, max_n> colour{}, size{};

    // Label each class by order of first appearance. The next vertex may
    // enter any used class or start the next class, so each partition is
    // visited once. A mask records all cross edges for the partition.
    void visit(int n, int v = 0, int used = 0, Mask mask = 0) {
        if (v == n) {
            auto bounds = std::minmax_element(size.begin(), size.begin() + used);
            bool even = *bounds.second - *bounds.first <= 1;
            (even ? balanced : other)[used].push_back(mask);
            return;
        }
        for (int label = 0; label <= used; ++label) {
            Mask next = mask;
            for (int w = 0; w < v; ++w)
                if (colour[w] != label) next |= edge(v, w);
            colour[v] = label;
            ++size[label];
            visit(n, v + 1, std::max(used, label + 1), next);
            --size[label];
        }
    }
};

// A forbidden clique is present exactly when its edge mask is a subset
// of g. Sizes below three are irrelevant here because r starts at two.
Classes clique_masks(int n) {
    Classes masks;
    for (Mask vertices = 1; vertices < (Mask(1) << n); ++vertices) {
        int k = count(vertices);
        if (k < 3) continue;
        Mask mask = 0;
        for (int i = 0; i < n; ++i) if ((vertices >> i) & 1)
            for (int j = 0; j < i; ++j) if ((vertices >> j) & 1) mask |= edge(i, j);
        masks[k].push_back(mask);
    }
    return masks;
}

int first_r(int n, Mask g, const Classes& cliques) {
    for (int k = n; k >= 3; --k)
        for (Mask c : cliques[k]) if ((g & c) == c) return k;
    return 2;
}

int turan_edges(int n, int r) {
    int a = n / r, b = n % r;
    return (n*n - (r-b)*a*a - b*(a+1)*(a+1)) / 2;
}

bool edit_bound(int distance, int t, int n, int r) {
    // distance <= 3t + n sqrt(2t/r). Square only a positive excess.
    int excess = distance - 3*t;
    return excess <= 0 || r*excess*excess <= 2*n*n*t;
}

void check(Mask g, int n, int r, const Partitions& p) {
    int e = count(g), t = turan_edges(n, r) - e;
    require(t >= 0, "edge deficit", n, r, g);
    bool edits = false, deletions = false;
    for (Mask h : p.balanced[r]) {
        // The symmetric difference counts additions and deletions once.
        if (edit_bound(count(g ^ h), t, n, r)) edits = true;
        // Deleting just the internal edges leaves an r-colourable subgraph.
        if (count(g & ~h) <= t) deletions = true;
        if (edits && deletions) return;
    }
    require(edits, "edit bound", n, r, g);
    // Also check the stronger deletion certificate internal <= e(H)-e(G).
    // For balanced masks the right side is t. For other masks it may be less.
    for (Mask h : p.other[r])
        if (count(g & ~h) <= count(h) - e) return;
    require(false, "deletion certificate", n, r, g);
}
}  // namespace

int main() {
    int graphs = 0, cases = 0, examples = 0;
    for (int n = 3; n <= max_n; ++n) {
        Partitions p;
        p.visit(n);
        auto cliques = clique_masks(n);
        for (int r = 2; r <= n; ++r) {
            require(!p.balanced[r].empty(), "missing partition", n, r, 0);
            for (Mask h : p.balanced[r])
                require(count(h) == turan_edges(n, r), "balanced mask", n, r, h);
        }
        // Every labelled complete bipartite graph at one edge of deficit
        // on 2a vertices has closest balanced copy at distance 2a-1.
        if (n % 2 == 0) {
            for (Mask g : p.other[2]) if (count(g) == turan_edges(n, 2) - 1) {
                int best = n*n;
                for (Mask h : p.balanced[2]) best = std::min(best, count(g ^ h));
                require(best == n - 1, "bipartite edit distance", n, 2, g);
                ++examples;
            }
        }
        int before = cases;
        for (Mask g = 0; g < (Mask(1) << (n*(n-1)/2)); ++g) {
            ++graphs;
            for (int r = first_r(n, g, cliques); r <= n; ++r) {
                check(g, n, r, p);
                ++cases;
            }
        }
        std::printf("order %d: %d cases\n", n, cases - before);
    }
    require(graphs == 2131016 && cases == 10109098 && examples == 19,
            "enumeration totals", 0, 0, 0);
    std::printf("PASS stability: %d graphs, %d eligible (G,r) pairs, %d sharpness examples\n",
                graphs, cases, examples);
}
