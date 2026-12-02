// List the 16-subsets L containing zero in Z/a for which at least 16
// shifts k satisfy L subset (L+k) union (L-k). Each line prints L and
// its entire set of such shifts, both as unsigned bit masks.
#include <cstdint>
#include <cstdlib>
#include <iostream>

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    const int a = std::atoi(argv[1]);
    if (a != 30 && a != 31) return 1;
    using Mask = std::uint64_t;
    const Mask limit = Mask{1} << (a - 1);
    const Mask all = (Mask{1} << a) - 1;
    const auto rotate = [&](Mask x, int k) {
        return ((x << k) | (x >> (a - k))) & all;
    };
    // Enumerate the other 15 elements in increasing mask order.
    Mask subset = (Mask{1} << 15) - 1;
    while (subset < limit) {
        const Mask low = (subset << 1) | 1;
        Mask shifts = 1;
        int missing = 0;
        for (int k = 1; 2 * k <= a; ++k) {
            if ((low & ~(rotate(low, k) | rotate(low, a - k))) == 0) {
                shifts |= (Mask{1} << k) | (Mask{1} << (a - k));
            } else {
                missing += 2 * k == a ? 1 : 2;
                if (missing > a - 16) break;
            }
        }
        if (missing <= a - 16) std::cout << low << ' ' << shifts << '\n';
        // Move the lowest movable one left, packing the displaced ones
        // against the low end (the next integer with the same popcount).
        const Mask bit = subset & -subset;
        const Mask moved = subset + bit;
        subset = moved | (((moved ^ subset) >> 2) / bit);
    }
}
