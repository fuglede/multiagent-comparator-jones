// Affine cancellation for the two Laurent identities in jones-genus-two.py.
// Each term represents c * X^(f dot (m,1)). No bound is placed on m.
// The driver supplies every allowed singleton pattern up to symmetry.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

#ifdef NDEBUG
#error Run the affine check with assertions enabled.
#endif

using Integer = long long;
using Row = std::array<Integer, 10>;
using Matrix = std::array<Row, 10>;
struct Term {
    Row f{};
    int c = 0;
};
using Poly = std::vector<Term>;

int n, odd;
Poly equations[2];
Row units;
std::set<Matrix> answers;
int nodes = 0;

// The first n rows of S express the original lengths as affine functions
// of the remaining original coordinates, with denominator S[n][n].
// An eliminated coordinate has a zero column. The last row gives 1.
bool admissible(const Row& r, int i, Integer d) {
    // The free coordinates have their initial parities. The row value
    // must equal d times an integer of the parity required at edge i.
    Integer b = r[n] - (i < odd ? d : 0), g = d;
    bool fixed = true;
    for (int j = 0; j < n; ++j) {
        if (j < odd) b += r[j];
        if (r[j]) {
            g = std::gcd(g, r[j]);
            fixed = false;
        }
    }
    if (b % (2*g)) return false;
    if (fixed && r[n] == 0) return false;
    if (fixed && i < odd && !units[i] && std::abs(r[n]) == d) return false;
    return true;
}

// Restrict to (a-b) dot (m,1) = 0 in the current free coordinates.
// The argument rows are distinct and already substituted.
bool restrict_to(const Matrix& s, const Row& a, const Row& b, Matrix& out) {
    Row v{};
    for (int j = 0; j <= n; ++j) v[j] = a[j]-b[j];
    int p = 0;
    while (p < n && !v[p]) ++p;
    if (p == n) {
        assert(v[n]);
        return false;
    }
    const Integer d = s[n][n], h = std::abs(v[p]), sign = v[p] < 0 ? -1 : 1;
    for (int i = 0; i <= n; ++i) {
        for (int j = 0; j <= n; ++j) {
            Integer z = h*s[i][j] - sign*s[i][p]*v[j];
            assert(z % d == 0);
            out[i][j] = z / d;
            assert(std::abs(out[i][j]) <= 100000);
        }
        if (i < n && !admissible(out[i], i, h)) return false;
    }
    assert(out[n][n] == h);
    return true;
}

Poly collect(const Matrix& s, const Poly& input) {
    Poly p;
    for (const Term& t : input) {
        Term a;
        a.c = t.c;
        for (int i = 0; i <= n; ++i) if (t.f[i])
            for (int j = 0; j <= n; ++j)
                a.f[j] += s[i][j]*t.f[i];
        p.push_back(a);
    }
    std::sort(p.begin(), p.end(), [](const Term& a, const Term& b){ return a.f < b.f; });
    Poly out;
    for (const Term& t : p) {
        if (!out.empty() && out.back().f == t.f) out.back().c += t.c;
        else out.push_back(t);
    }
    out.erase(std::remove_if(out.begin(), out.end(),
                             [](const Term& t){ return !t.c; }), out.end());
    return out;
}

void solve(const Matrix& s, int free) {
    ++nodes;
    Poly p = collect(s, equations[0]);
    if (p.empty()) p = collect(s, equations[1]);
    if (p.empty()) {
        answers.insert(s);
        return;
    }
    if (!free) return;

    // At a solution every term needs at least its own mass of opposite
    // terms at the same exponent. Use one term for branching. A partial
    // list already as long as our best list can be ignored altogether.
    std::vector<Matrix> best;
    for (const Term& u : p) {
        std::vector<Matrix> choices;
        int mass = 0;
        for (const Term& t : p) if (t.c*u.c < 0) {
            Matrix next{};
            if (restrict_to(s, u.f, t.f, next)) {
                choices.push_back(next);
                mass += std::abs(t.c);
                if (!best.empty() && choices.size() >= best.size()) break;
            }
        }
        if (!best.empty() && choices.size() >= best.size()) continue;
        if (mass < std::abs(u.c)) return;
        best.swap(choices);
    }
    assert(!best.empty());
    for (const auto& next : best) solve(next, free-1);
}

int main() {
    std::cin >> n >> odd;
    assert(1 <= odd && odd <= n && n <= 9);
    for (Poly& p : equations) {
        int c;
        while (std::cin >> c && c) {
            Term t;
            assert(-100 <= c && c <= 100 && p.size() < 200);
            t.c = c;
            for (int i = 0; i <= n; ++i) {
                std::cin >> t.f[i];
                assert(-3 <= t.f[i] && t.f[i] <= 3);
            }
            p.push_back(t);
        }
        assert(std::cin && !p.empty());
    }
    int count;
    std::cin >> count;
    assert(count > 0);
    for (int j = 0; j < count; ++j) {
        Matrix s{};
        int free = n;
        for (int i = 0; i <= n; ++i) {
            if (i < odd) std::cin >> units[i];
            assert(std::cin && std::abs(units[i]) <= 1);
            if (units[i]) {
                s[i][n] = units[i];
                --free;
            } else s[i][i] = 1;
        }
        solve(s, free);
    }
    std::cout << nodes << " " << answers.size() << "\n";
    for (const Matrix& s : answers) {
        for (int i = 0; i < n; ++i)
            for (int j = 0; j <= n; ++j) std::cout << s[i][j] << " ";
        std::cout << s[n][n] << "\n";
    }
}
