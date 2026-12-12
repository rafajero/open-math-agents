#include <cstdint>
#include <iostream>
#include <vector>

struct Witness {
    unsigned arcs;
    unsigned width;
};

bool edge(unsigned arcs, unsigned i, unsigned j) {
    if (i == j) return false;
    if (i > j) return !edge(arcs, j, i);
    return (arcs >> (j * (j - 1) / 2 + i)) & 1U;
}

bool local_median(unsigned arcs, unsigned width) {
    for (unsigned i = 0; i < width; ++i) {
        unsigned wins = 0;
        for (unsigned j = i + 1; j < width; ++j) {
            wins += edge(arcs, i, j);
            if (2 * wins < j - i) return false;
        }
    }
    for (unsigned j = 1; j < width; ++j) {
        unsigned wins = 0;
        for (unsigned i = j; i-- > 0;) {
            wins += edge(arcs, i, j);
            if (2 * wins < j - i) return false;
        }
    }
    return true;
}

bool has_early_ends(unsigned arcs, unsigned width) {
    for (unsigned a = 0; a < width; ++a)
        for (unsigned e = a + 1; e < width; ++e)
            for (unsigned b = e + 1; b < width; ++b)
                for (unsigned c = e + 1; c < width; ++c)
                    for (unsigned d = e + 1; d < width; ++d)
                        if (b != c && c != d && b != d &&
                            edge(arcs, a, b) && edge(arcs, c, b) &&
                            edge(arcs, c, d) && edge(arcs, e, d))
                            return true;
    return false;
}

int main(int argc, char**) {
    for (unsigned width : {6U, 7U}) {
        unsigned local = 0, failures = 0, first = 0;
        const unsigned max = 1U << (width * (width - 1) / 2);
        for (unsigned arcs = 0; arcs < max; ++arcs) {
            if (!local_median(arcs, width)) continue;
            ++local;
            const bool found = has_early_ends(arcs, width);
            if (argc > 1) std::cout << width << ' ' << arcs << ' ' << found << '\n';
            if (!found) {
                if (failures == 0) first = arcs;
                ++failures;
            }
        }
        std::cerr << width << ' ' << max << ' ' << local << ' ' << failures << ' ' << first << '\n';
    }
}
