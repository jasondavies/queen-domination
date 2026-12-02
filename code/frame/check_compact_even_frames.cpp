// Compact mixed-colour frames on Q78, Q86, Q94. See paper/neuhaus-mod6-gaps.md.
// Compile with clang++ or g++ -std=c++20 -O3.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

using Mask = unsigned __int128;

int size(Mask bits) {
    return std::popcount(static_cast<uint64_t>(bits))
         + std::popcount(static_cast<uint64_t>(bits >> 64));
}

int first(Mask bits) {
    assert(bits);
    uint64_t low = static_cast<uint64_t>(bits);
    return low ? std::countr_zero(low) : 64 + std::countr_zero(static_cast<uint64_t>(bits >> 64));
}

int index_of(int label) {
    assert(label % 2 && -127 <= label && label <= 127);
    return (label + 127) / 2;
}

int label_of(int index) { return 2*index - 127; }

struct Moments { int sum = 0, squares = 0; };

std::vector<Moments> axis_choices(int n, const std::set<int>& empty) {
    // Slide an n-line board over the empty set. Every other line is occupied.
    int repeats = n/2 - (n - static_cast<int>(empty.size()));
    assert(repeats == 0 || repeats == 1);
    std::vector<Moments> choices;
    for (int start = *empty.rbegin() - n + 1; start <= *empty.begin(); ++start) {
        Moments base;
        for (int u = start; u < start+n; ++u) {
            if (!empty.contains(u)) {
                base.sum += u;
                base.squares += u*u;
            }
        }
        if (!repeats) {
            choices.push_back(base);
        } else {
            for (int u = start; u < start+n; ++u) {
                if (!empty.contains(u))
                    choices.push_back({base.sum + u, base.squares + u*u});
            }
        }
    }
    return choices;
}

// Realize the first moments in each family and their joint second moment by
// extra odd diagonal labels, allowing repeated labels and any board position.
bool fill(int dc, int sc, int dsum, int ssum, int squares, int bound) {
    if (squares < 0 || std::abs(dsum) > dc*bound || std::abs(ssum) > sc*bound
            || (dsum-dc) % 2 || (ssum-sc) % 2) return false;
    if (dc < sc) return fill(sc, dc, ssum, dsum, squares, bound);
    if (dc + sc > 2) {
        for (int v = 1-bound; v < bound; v += 2)
            if (fill(dc-1, sc, dsum-v, ssum, squares-v*v, bound)) return true;
        return false;
    }
    if (dc <= 1) return dsum*dsum + ssum*ssum == squares;
    // dc = 2, sc = 0. The squared difference of the unknowns is fixed.
    int delta = 2*squares - dsum*dsum;
    if (delta < 0) return false;
    int root = static_cast<int>(std::sqrt(delta));
    while ((root+1)*(root+1) <= delta) ++root;
    while (root*root > delta) --root;
    return root*root == delta && (dsum-root-2) % 4 == 0
        && std::abs(dsum-root) <= 2*bound && std::abs(dsum+root) <= 2*bound;
}

struct Search {
    int z, n, bound;
    std::uint64_t frames = 0, leaves = 0, hits = 0;
    std::array<Mask, 128> adjacent{};
    std::vector<Moments> xs, ys;

    explicit Search(int parameter) : z(parameter), n(4*parameter-2), bound(0) {}

    bool compatible(Mask diffs, Mask sums) const {
        Moments dm, sm;
        auto count = [](Mask labels, Moments& m) {
            while (labels) {
                int v = label_of(first(labels));
                labels &= labels-1;
                m.sum += v;
                m.squares += v*v;
            }
        };
        count(diffs, dm);
        count(sums, sm);
        int known = dm.squares + sm.squares;
        for (int v = 2-z; v <= z-2; v += 2) known += 2*v*v;
        int dc = z-size(diffs), sc = z-size(sums);
        for (const auto& x : xs) for (const auto& y : ys)
            if (fill(dc, sc, y.sum-x.sum-dm.sum, y.sum+x.sum-sm.sum,
                     2*(x.squares+y.squares)-known, bound)) return true;
        return false;
    }

    void visit(Mask undecided, Mask diffs, Mask sums) {
        int pivot = -1, largest = 0;
        for (Mask rest = undecided; rest; rest &= rest-1) {
            int t = first(rest);
            int degree = size(adjacent[t] & ~sums);
            if (degree > largest) { largest = degree; pivot = t; }
        }
        if (pivot < 0) {
            ++leaves;
            if (compatible(diffs, sums)) ++hits;
            return;
        }
        Mask bit = Mask(1) << pivot;
        if (size(diffs) < z) visit(undecided ^ bit, diffs | bit, sums);
        Mask forced = sums | adjacent[pivot];
        if (size(forced) <= z) visit(undecided ^ bit, diffs, forced);
    }

    void frame(const std::set<int>& common, const std::set<int>& band, int cx, int ry) {
        ++frames;
        std::set<int> empty_x = common, empty_y = common;
        adjacent.fill(0);
        Mask touched = 0;
        auto target = [&](int x, int y) {
            int t = index_of(y-x), s = index_of(y+x);
            touched |= Mask(1) << t;
            adjacent[t] |= Mask(1) << s;
        };
        for (int v : band) {
            if (v != cx) {
                empty_x.insert(v);
                for (int y : common) target(v, y);
            }
            if (v != ry) {
                empty_y.insert(v);
                for (int x : common) target(x, v);
            }
        }
        xs = axis_choices(n, empty_x);
        ys = axis_choices(n, empty_y);
        visit(touched, 0, 0);
    }

    std::set<int> band_from(int start) const {
        std::set<int> result;
        for (int v = start; v <= start+z-2; v += 2) {
            result.insert(v);
            result.insert(-v);
        }
        return result;
    }

    void run() {
        // Both +/-h must fit on the board. In the complementary band at least
        // one of +/-g survives, and the opposite endpoint is at most two inward.
        for (int a = 1; 2*(a+z-2) <= n-1; ++a) {
            const int h = a+z-2;
            bound = 2*(n-1-h);
            auto common = band_from(a);
            for (int b = 0; 2*(b+z-2)-2 <= n-1; ++b) {
                if ((a-b) % 2 == 0) continue;
                auto band = band_from(b);
                std::vector<int> holes;
                if (band.size() == static_cast<unsigned>(z))
                    holes.assign(band.begin(), band.end());
                holes.push_back(n); // Outside the band, so deletes nothing.
                for (int cx : holes) for (int ry : holes)
                    if (cx <= ry) frame(common, band, cx, ry);
            }
        }
    }
};

int main() {
    for (int z : {20, 22, 24}) {
        Search s(z);
        s.run();
        std::cout << "n=" << s.n << " frames=" << s.frames << " leaves=" << s.leaves
                  << " compatible=" << s.hits << std::endl;
        if (s.hits != 0 || s.leaves == 0) return 1;
    }
}
