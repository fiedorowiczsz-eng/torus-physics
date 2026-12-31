// TorPhy lattice dynamics. One implementation for every admissible state.
// C++17, binary64, deterministic reductions on a single thread.
// Build without fast-math or floating-point contraction.
#include <algorithm>
#include <array>
#include <charconv>
#include <climits>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <exception>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <locale>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace pcu {
using std::size_t;
static_assert(sizeof(double) == 8 && std::numeric_limits<double>::is_iec559 && CHAR_BIT == 8);
using std::abs;
using std::max;
using std::vector;
constexpr double pi = 3.1415926535897932384626433832795;
constexpr double alpha = 1. / 16., q = .5, J = 4., S = 4.;
using D = vector<double>;
struct V {
    double x, y, z, t;
};
static_assert(sizeof(V) == 4 * sizeof(double));
using VV = vector<V>;
inline V operator+(V a, V b) {
    return {a.x + b.x, a.y + b.y, a.z + b.z, a.t + b.t};
}
inline V operator-(V a, V b) {
    return {a.x - b.x, a.y - b.y, a.z - b.z, a.t - b.t};
}
inline V operator*(double k, V a) {
    return {k * a.x, k * a.y, k * a.z, k * a.t};
}
inline double dot(V a, V b) {
    return (a.x * b.x + a.y * b.y) + (a.z * b.z + a.t * b.t);
}
inline double sq(V a) {
    return dot(a, a);
}
inline double inf(V a) {
    return max(max(abs(a.x), abs(a.y)), max(abs(a.z), abs(a.t)));
}
inline V proj(V a, V b) {
    return b - dot(a, b) * a;
}
// normal(A,B,C).v = det(A,B,C,v).
inline V normal(V A, V B, V C) {
    const double u = A.x * B.y - A.y * B.x, v = A.x * B.z - A.z * B.x, w = A.x * B.t - A.t * B.x;
    const double x = A.y * B.z - A.z * B.y, y = A.y * B.t - A.t * B.y, z = A.z * B.t - A.t * B.z;
    return {-x * C.t + y * C.z - z * C.y, v * C.t - w * C.z + z * C.x, -u * C.t + w * C.y - y * C.x,
            u * C.z - v * C.y + x * C.x};
}
inline void need(bool ok, const char *why) {
    if (!ok) {
        throw std::runtime_error(why);
    }
}
inline double wrap(double x) {
    return abs(x) <= pi ? x : std::remainder(x, 2 * pi);
}
struct Face {
    int a, b, c, d;
};
struct Tri {
    int i, j, k;
};
struct Tet {
    int i, j, k, l, sign;
};
// Packed state: U and P have four adjacent components. Links use three axis blocks.
struct State {
    int n;
    VV u, p;
    D t, e;
    explicit State(int count) : n(count), u(n), p(n), t(3 * n), e(3 * n) {}
    void read(const double *z) {
        std::memcpy(u.data(), z, sizeof(V) * size_t(n));
        std::memcpy(p.data(), z + 4 * n, sizeof(V) * size_t(n));
        std::copy_n(z + 8 * n, 3 * n, t.begin());
        std::copy_n(z + 11 * n, 3 * n, e.begin());
    }
    void write(double *z) const {
        std::memcpy(z, u.data(), sizeof(V) * size_t(n));
        std::memcpy(z + 4 * n, p.data(), sizeof(V) * size_t(n));
        std::copy(t.begin(), t.end(), z + 8 * n);
        std::copy(e.begin(), e.end(), z + 11 * n);
    }
};
// Gauss-Jacobi for the probability density (a+1)(1-x)^a, 0<=x<=1.
// The Jacobi matrix is constructed on [-1,1]. Locate its eigenvalues
// by Sturm bisection. Squared first components give the probability weights.
struct Node {
    double x, w;
};
vector<Node> gauss(int k, int a) {
    using R = long double;
    vector<R> diag(k), sub(k);
    for (int i = 0; i < k; ++i) {
        R z = 2 * i + a;
        diag[i] = z == 0 ? 0 : -R(a * a) / (z * (z + 2));
        if (i > 0) {
            sub[i] = 2 * R(i) * (i + a) / (z * std::sqrt(z * z - 1));
        }
    }
    vector<Node> nodes;
    for (int root = 0; root < k; ++root) {
        R l = -1, h = 1;
        for (int iter = 0; iter < std::numeric_limits<R>::digits + 4; ++iter) {
            R x = (l + h) / 2;
            if (x == l || x == h) {
                break;
            }
            int count = 0;
            R pivot = 1;
            for (int i = 0; i < k; ++i) {
                pivot = diag[i] - x - sub[i] * sub[i] / pivot;
                if (pivot == 0) {
                    pivot = -std::numeric_limits<R>::min();
                }
                if (pivot < 0) {
                    ++count;
                }
            }
            if (count <= root) {
                l = x;
            } else {
                h = x;
            }
        }
        R x = (l + h) / 2, prev = 0, y = 1, squares = 1;
        for (int j = 0; j + 1 < k; ++j) {
            R next = ((x - diag[j]) * y - sub[j] * prev) / sub[j + 1];
            prev = y;
            y = next;
            squares += y * y;
        }
        nodes.push_back({double((x + 1) / 2), double(1 / squares)});
    }
    R weight = 0, moment = 0;
    for (auto node : nodes) {
        weight += node.w;
        moment += node.x * node.w;
    }
    need(abs(weight - 1) < 5e-13L && abs(moment - 1.L / (a + 2)) < 5e-13L, "Jacobi moments");
    for (auto &node : nodes) {
        node.w /= double(weight);
    }
    return nodes;
}
// Bound the truncated series for (1-T)^(-2) on a simplex. For volumes
// expand about the midpoint of the enclosure rather than its left end.
double radius_limit(int k, int dimension) {
    double lo = 0, hi = .9;
    for (int j = 0; j < 60; ++j) {
        double x = (lo + hi) / 2, ratio = dimension == 2 ? x : x / (2 - x);
        if (2 * (k + 1) * std::pow(ratio, k) / ((1 - x) * (1 - x)) <
            (dimension == 2 ? 5.e-14 : 5.e-13)) {
            lo = x;
        } else {
            hi = x;
        }
    }
    return lo * .99999;
}

struct Rule {
    int k;
    double bound;
    D a, b, c, d, e, f, g;
    // Stick-breaking coordinates on the uniform simplex. Columns a..c
    // (a..f for volume) equal twice the pairwise barycentric products.
    Rule(int order, int dim) : k(order), bound(radius_limit(k, dim)) {
        int count = dim == 2 ? k * k : k * k * k;
        for (auto col : {&a, &b, &c, &d, &e, &f, &g}) {
            col->reserve(count);
        }
        auto first = gauss(k, dim - 1), second = gauss(k, dim - 2);
        auto third = dim == 3 ? gauss(k, 0) : vector<Node>{};
        for (auto u : first) {
            for (auto v : second) {
                double x = u.x, y = (1 - x) * v.x, rem = (1 - x) * (1 - v.x), w = u.w * v.w;
                if (dim == 2) {
                    a.push_back(2 * x * y);
                    b.push_back(2 * x * rem);
                    c.push_back(2 * y * rem);
                    d.push_back(x * w);
                    e.push_back(y * w);
                    f.push_back(rem * w);
                } else {
                    for (auto z : third) {
                        double p = rem * z.x, t = rem * (1 - z.x);
                        a.push_back(2 * x * y);
                        b.push_back(2 * x * p);
                        c.push_back(2 * x * t);
                        d.push_back(2 * y * p);
                        e.push_back(2 * y * t);
                        f.push_back(2 * p * t);
                        g.push_back(w * z.w);
                    }
                }
            }
        }
    }
};

// The chart is checked at input and after each subflow regardless of output cadence.
struct Stats {
    double mindot = 1, maxp = 0, maxe = 0, maxphi = 0, norm = 0, tan = 0, branch = 0, field_err = 0,
           end_err = 0, lift = 0, rtri = 0, imax = 0, lmax = 0, eimp = 0, maxdth = 0;
    int it[3] = {};
};
struct Window {
    Stats worst{};
    int iterations[3] = {};
    void add(const Stats &s) {
        worst.mindot = std::min(worst.mindot, s.mindot);
        for (int i = 0; i < 3; ++i) {
            iterations[i] = max(iterations[i], s.it[i]);
        }
        for (auto ptr : {&Stats::maxp, &Stats::maxe, &Stats::maxphi, &Stats::norm, &Stats::tan,
                         &Stats::branch, &Stats::field_err, &Stats::end_err, &Stats::lift,
                         &Stats::rtri, &Stats::imax, &Stats::lmax, &Stats::eimp, &Stats::maxdth}) {
            worst.*ptr = max(worst.*ptr, s.*ptr);
        }
    }
};
// Primal sites are indexed by (x*n+y)*n+z. A dual site i lies at i+(1/2,1/2,1/2).
struct Grid {
    int n, N, M;
    vector<std::array<int, 6>> near;
    vector<Face> face;
    vector<Tri> tri;
    vector<Tet> tet;
    vector<Rule> rules, vol;
    D times, weights;
    State z;
    VV grad, tmp, vel, m0, m1, mw, b, delta, force;
    D r, loss, a0, b0, a1, b1, tm, em, phi, g, aa, flow, nm;

    explicit Grid(int size)
        : n(size), N(n * n * n), M(3 * N), near(N), face(M), tri(4 * M), tet(24 * N), z(N), grad(N),
          tmp(N), vel(N), m0(N), m1(N), mw(N), b(N), delta(N), force(N), r(M), loss(M), a0(M),
          b0(M), a1(M), b1(M), tm(M), em(M), phi(M), g(M), aa(M), flow(M), nm(N) {
        for (auto node : gauss(4, 0)) {
            times.push_back(node.x);
            weights.push_back(node.w);
        }
        for (int k : {3,  4,  5,  6,  7,  8,  10, 12, 14, 16,  18,  20,
                      24, 28, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144}) {
            rules.emplace_back(k, 2);
        }
        for (int k :
             {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 28, 32}) {
            vol.emplace_back(k, 3);
        }

        int stride[3] = {n * n, n, 1};
        for (int i = 0; i < N; ++i) {
            for (int a = 0; a < 3; ++a) {
                int d = stride[a], v = (i / d) % n;
                near[i][a] = i + (v == n - 1 ? 1 - n : 1) * d;
                near[i][a + 3] = i + (v == 0 ? n - 1 : -1) * d;
            }
        }
        for (int i = 0; i < N; ++i) {
            for (int ax = 0; ax < 3; ++ax) {
                int y = (ax + 1) % 3, k = (ax + 2) % 3, e = ax * N + i;
                face[e] = {y * N + i, k * N + near[i][y], y * N + near[i][k], k * N + i};
                int h = near[i][3 + k], f = near[i][3 + y];
                int x[4] = {near[h][3 + y], h, i, f};
                for (int l = 0; l < 4; ++l) {
                    tri[4 * e + l] = {x[l], x[(l + 1) & 3], x[(l + 2) & 3]};
                }
            }
            int base = near[near[near[i][3]][4]][5], p = 0;
            for (int y = 0; y < 2; ++y) {
                for (int k = 0; k < 2; ++k) {
                    int a = base;
                    if (y) {
                        a = near[a][1];
                    }
                    if (k) {
                        a = near[a][2];
                    }
                    int d[3] = {0, 1 + 3 * y, 2 + 3 * k}, ord[3] = {0, 1, 2};
                    do {
                        int j = near[a][d[ord[0]]], v = near[j][d[ord[1]]], w = near[v][d[ord[2]]];
                        int sig = ((ord[0] + 1) % 3 == ord[1] ? 1 : -1) * (1 - 2 * y) * (1 - 2 * k);
                        tet[24 * i + p++] = {a, j, v, w, sig};
                    } while (std::next_permutation(ord, ord + 3));
                }
            }
        }
    }
    inline double curl(const D &t, int e) const {
        const Face f = face[e];
        return t[f.a] + t[f.b] - t[f.c] - t[f.d];
    }
    void chart(Stats &s) const {
        for (int i = 0; i < N; ++i) {
            double x = sq(z.u[i]), y = sq(z.p[i]), t = dot(z.u[i], z.p[i]);
            need(abs(x - 1) < 1e-11 && abs(t) < 1e-11, "unit or tangent constraint");
            need(y <= .1 * .1, "momentum bound");
            s.norm = max(s.norm, abs(x - 1));
            s.tan = max(s.tan, abs(t));
            s.maxp = max(s.maxp, std::sqrt(y));
            for (int a = 0; a < 3; ++a) {
                double m = dot(z.u[i], z.u[near[i][a]]);
                need(m > .6, "neighbour dot product");
                s.mindot = std::min(s.mindot, m);
            }
        }
        for (int e = 0; e < M; ++e) {
            double ph = abs(wrap(curl(z.t, e)));
            need(abs(z.e[e]) < 1. && ph < pi / 3 - .08 && std::isfinite(z.t[e]), "W1 chart");
            s.maxe = max(s.maxe, abs(z.e[e]));
            s.maxphi = max(s.maxphi, ph);
        }
    }
    // Tangential gradient of the dual star. Count 12 unordered orthogonal pairs twice.
    void star(const VV &u) {
        std::fill(grad.begin(), grad.end(), V{});
        for (int i = 0; i < N; ++i) {
            V x = u[i], w[6], dz[6], acc{};
            double t[6], f[6], s[6];
            for (int a = 0; a < 6; ++a) {
                V y = u[near[i][a]];
                double d = t[a] = dot(x, y);
                need(d > .5, "star chart");
                f[a] = (2. / 3) * (2 * d + 1) / ((2 * d - 1) * (d + 1));
                w[a] = f[a] * (y - d * x);
                s[a] = sq(w[a]);
                dz[a] = .5 * w[a];
            }
            for (int a = 0; a < 6; ++a) {
                for (int j = a + 1; j < 6; ++j) {
                    if (j - a != 3) {
                        double g0 = dot(w[a], w[j]);
                        dz[a] = dz[a] + 4. * (s[j] * w[a] - g0 * w[j]);
                        dz[j] = dz[j] + 4. * (s[a] * w[j] - g0 * w[a]);
                    }
                }
            }

            for (int a = 0; a < 6; ++a) {
                int j = near[i][a];
                double d = t[a];
                V dv = f[a] * dz[a];
                double dt = (2 / (2 * d + 1) - 2 / (2 * d - 1) - 1 / (d + 1)) * dot(dz[a], w[a]) -
                            dot(dv, x);
                acc = acc + (dt * u[j] - d * dv);
                grad[j] = grad[j] + (dv + dt * x);
            }
            grad[i] = grad[i] + acc;
        }
        for (int i = 0; i < N; ++i) {
            grad[i] = alpha * proj(u[i], grad[i]);
        }
    }
    void Vstep(double tau) {
        star(z.u);
        for (int i = 0; i < N; ++i) {
            z.p[i] = z.p[i] - tau * grad[i];
        }
    }
    // Derivative of the real part of the four raw clocks around each oriented face.
    void wvec(const D &t, const D &e, D &dt, D &de) {
        for (int i = 0; i < M; ++i) {
            double x = S * S - e[i] * e[i];
            need(x > 0, "link pole");
            r[i] = std::sqrt(x) / S;
        }
        std::fill(g.begin(), g.end(), 0.);
        std::fill(de.begin(), de.end(), 0.);
        for (int i = 0; i < M; ++i) {
            Face m = face[i];
            double R = r[m.a] * r[m.d] * r[m.b] * r[m.c];
            double ang = wrap(curl(t, i)), val = R * std::cos(ang), ss = R * std::sin(ang);
            g[m.a] += val;
            g[m.b] += val;
            g[m.c] += val;
            g[m.d] += val;
            de[m.a] += ss;
            de[m.b] += ss;
            de[m.c] -= ss;
            de[m.d] -= ss;
        }
        for (int i = 0; i < M; ++i) {
            dt[i] = -q * J * e[i] * g[i] / (S * S - e[i] * e[i]);
            de[i] *= q * J;
        }
    }
    // K = -j and its transpose use the same barycentric moments on both diagonals.
    template <bool Current> void triangle(const VV &x, const VV &v, const D &angle, Stats &st) {
        if (!Current) {
            std::fill(force.begin(), force.end(), V{});
        }
        need(!rules.empty(), "missing triangle rules");
        for (int e = 0; e < M; ++e) {
            double sum = 0;
            for (int j = 4 * e; j < 4 * e + 4; ++j) {
                const Tri h = tri[j];
                const V x0 = x[h.i], x1 = x[h.j], x2 = x[h.k];
                const double a01 = 1 - dot(x0, x1), a02 = 1 - dot(x0, x2), a12 = 1 - dot(x1, x2);
                const double u0 = max({0., a01, a12}), v0 = max(0., a02);
                need(u0 < .5 && v0 < 1.5, "triangle chart");
                const double rt = v0 >= 2 * u0 ? v0 / 2 : u0 * u0 / (2 * u0 - v0 / 2);
                const double rho = std::min(rt, max(u0, v0) * (2. / 3.));
                st.rtri = max(st.rtri, rho);
                size_t id = 0;
                while (id < rules.size() && rho > rules[id].bound) {
                    ++id;
                }
                need(id < rules.size() && rho <= rules[id].bound, "triangle quadrature bound");
                const Rule &t = rules[id];
                double wa[4] = {}, wb[4] = {}, wc[4] = {};
                const int end = t.k * t.k;
                int i = 0;
                for (; i + 3 < end; i += 4) {
                    for (int m = 0; m < 4; ++m) {
                        int l = i + m;
                        double d0 = 1 - (a01 * t.a[l] + a02 * t.b[l] + a12 * t.c[l]);
                        double inv = 1 / (d0 * d0);
                        wa[m] += inv * t.d[l];
                        wb[m] += inv * t.e[l];
                        wc[m] += inv * t.f[l];
                    }
                }
                double w0 = (wa[0] + wa[1]) + (wa[2] + wa[3]);
                double w1 = (wb[0] + wb[1]) + (wb[2] + wb[3]);
                double w2 = (wc[0] + wc[1]) + (wc[2] + wc[3]);
                for (; i < end; ++i) {
                    double d0 = 1 - (a01 * t.a[i] + a02 * t.b[i] + a12 * t.c[i]);
                    double inv = 1 / (d0 * d0);
                    w0 += inv * t.d[i];
                    w1 += inv * t.e[i];
                    w2 += inv * t.f[i];
                }
                const V w = (1 / (8 * pi * pi)) * normal(x0, x1 - x0, x2 - x0);
                if (Current) {
                    sum += w0 * dot(w, v[h.i]) + w1 * dot(w, v[h.j]) + w2 * dot(w, v[h.k]);
                } else {
                    force[h.i] = force[h.i] + (w0 * angle[e]) * w;
                    force[h.j] = force[h.j] + (w1 * angle[e]) * w;
                    force[h.k] = force[h.k] + (w2 * angle[e]) * w;
                }
            }
            if (Current) {
                flow[e] = sum;
            }
        }
    }
    // Implicit midpoint for W1, including the full angle increment in the cotangent kick.
    void Wstep(double h, int index, Stats &st) {
        std::fill(a0.begin(), a0.end(), 0.);
        std::fill(b0.begin(), b0.end(), 0.);
        double err = 1.;
        for (int it = 0; it < 18; ++it) {
            for (int i = 0; i < M; ++i) {
                tm[i] = z.t[i] + .5 * a0[i];
                em[i] = z.e[i] + .5 * b0[i];
            }
            wvec(tm, em, a1, b1);
            err = 0;
            for (int i = 0; i < M; ++i) {
                a1[i] *= h;
                b1[i] *= h;
                err = max(err, max(abs(a1[i] - a0[i]), abs(b1[i] - b0[i])));
                need(abs(a1[i]) < .05 && abs(b1[i]) < .05, "field branch");
            }
            a1.swap(a0);
            b1.swap(b0);
            st.it[index] = it + 1;
            if (err < 3e-17) {
                break;
            }
        }
        need(err < 1e-15, "field convergence");
        st.field_err = max(err, st.field_err);
        for (int i = 0; i < M; ++i) {
            tm[i] = z.t[i] + a0[i];
        }
        for (int i = 0; i < M; ++i) {
            st.lift = max(st.lift, abs(wrap(curl(tm, i)) - wrap(curl(z.t, i)) - curl(a0, i)));
            st.maxdth = max(st.maxdth, abs(a0[i]));
        }
        need(st.lift < 2.e-13, "phase seam");
        triangle<false>(z.u, vel, a0, st);
        for (int i = 0; i < N; ++i) {
            z.p[i] = z.p[i] + force[i];
            st.eimp = max(st.eimp, inf(force[i]));
        }
        z.t.swap(tm);
        for (int i = 0; i < M; ++i) {
            z.e[i] += b0[i];
        }
    }
    // State and velocity on the normalized chord, parametrized by s in [0,1].
    void curve(double s) {
        for (int i = 0; i < N; ++i) {
            V y = (1. - s) * z.u[i] + s * b[i];
            nm[i] = 1. / std::sqrt(sq(y));
            tmp[i] = nm[i] * y;
            vel[i] = nm[i] * proj(tmp[i], b[i] - z.u[i]);
        }
    }
    // Dual segment moments of the transgressed volume form. Use a series near coincidence.
    void magnetic(const VV &u, const VV &v, const D &phi0) {
        std::fill(mw.begin(), mw.end(), V{});
        for (int ax = 0; ax < 3; ++ax) {
            for (int j = 0; j < N; ++j) {
                int i = near[j][ax + 3];
                double t = dot(u[i], u[j]), z0 = 1 - t;
                need(t > .5, "segment chart");
                double f = 0.;
                if (z0 < .03) {
                    for (int k = 10; k >= 1; --k) {
                        f = (1 + z0 * f) * (double(k) / (2 * k + 1));
                    }
                } else {
                    f = (std::acos(t) / std::sqrt(z0 * (1 + t)) - 1) / z0;
                }
                double I = (1 + f) / (2 * (1 + t)), K = (1 - t * f) / (2 * (1 + t)),
                       p = phi0[ax * N + j] / (2 * pi * pi);
                mw[i] = mw[i] + p * normal(u[i], u[j], I * v[i] + K * v[j]);
                mw[j] = mw[j] + p * normal(u[i], u[j], I * v[j] + K * v[i]);
            }
        }
    }
    // Endpoint covectors along the normalized chord supply the magnetic reaction.
    void endpoint() {
        std::fill(m0.begin(), m0.end(), V{});
        std::fill(m1.begin(), m1.end(), V{});
        for (size_t a = 0; a < times.size(); ++a) {
            double t = times[a], w = weights[a];
            curve(t);
            magnetic(tmp, vel, phi);
            for (int i = 0; i < N; ++i) {
                V dv = (w * nm[i]) * mw[i];
                m0[i] = m0[i] + (1 - t) * dv;
                m1[i] = m1[i] + t * dv;
            }
        }
        for (int i = 0; i < N; ++i) {
            m0[i] = proj(z.u[i], m0[i]);
            m1[i] = proj(b[i], m1[i]);
        }
    }
    void Tstep(double h, bool omit_magnetic, Stats &st) {
        double h0 = h / alpha;
        for (int i = 0; i < M; ++i) {
            phi[i] = omit_magnetic ? 0. : wrap(curl(z.t, i));
        }
        for (int i = 0; i < N; ++i) {
            delta[i] = h0 * proj(z.u[i], z.p[i]);
        }
        double err = 1.;
        for (int it = 0; it < 15; ++it) {
            for (int i = 0; i < N; ++i) {
                double a = sq(delta[i]);
                need(a < .02 * .02, "texture branch");
                st.branch = max(st.branch, std::sqrt(a));
                b[i] = std::sqrt(1. - a) * z.u[i] + delta[i];
            }
            endpoint();
            err = 0.;
            for (int i = 0; i < N; ++i) {
                vel[i] = h0 * proj(z.u[i], z.p[i] - m0[i]);
                err = max(err, inf(vel[i] - delta[i]));
            }
            st.it[1] = it + 1;
            if (err < 3.e-17 || it == 14) {
                break;
            }
            delta.swap(vel);
        }
        need(err < 4.e-16, "texture convergence");
        st.end_err = err;
        for (int i = 0; i < N; ++i) {
            double a = sq(delta[i]);
            z.p[i] = (1 / h0) * (std::sqrt(1. - a) * delta[i] - a * z.u[i]) - m1[i];
            st.lmax = max(st.lmax, max(inf(m0[i]), inf(m1[i])));
        }
        std::fill(aa.begin(), aa.end(), 0.);
        for (size_t a = 0; a < times.size(); ++a) {
            curve(times[a]);
            triangle<true>(tmp, vel, phi, st);
            for (int i = 0; i < M; ++i) {
                aa[i] += weights[a] * flow[i];
            }
        }
        for (int i = 0; i < M; ++i) {
            z.e[i] += q * aa[i];
            st.imax = max(st.imax, abs(q * aa[i]));
        }
        b.swap(z.u);
    }

    Stats step(double h, bool omit_magnetic) {
        Stats st;
        chart(st);
        Vstep(h / 2);
        chart(st);
        Wstep(h / 2, 0, st);
        chart(st);
        Tstep(h, omit_magnetic, st);
        chart(st);
        Wstep(h / 2, 2, st);
        chart(st);
        Vstep(h / 2);
        chart(st);
        return st;
    }
    // Read-only, positive decomposition: dual stars, kinetic energy, then
    // amplitude and phase losses on faces. Never renormalize the evolving state.
    void energy(double *out) {
        using R = long double;
        for (int i = 0; i < N; ++i) {
            const auto v = z.u[i];
            R a = v.x, b = v.y, c = v.z, d = v.t, nu = a * a + b * b + c * c + d * d;
            R x[6], y[6], w[6], v2 = 0, v4 = 0;
            for (int j = 0; j < 6; ++j) {
                const auto m = z.u[near[i][j]];
                R e = m.x, f = m.y, g = m.z, h = m.t;
                R inv = 1 / std::sqrt(nu * (e * e + f * f + g * g + h * h));
                R t = (a * e + b * f + c * g + d * h) * inv;
                R z0 = (2.L / 3) * (2 * t + 1) / ((2 * t - 1) * (t + 1)) * inv;
                x[j] = z0 * (a * f - b * e - c * h + d * g);
                y[j] = z0 * (a * g - c * e - d * f + b * h);
                w[j] = z0 * (a * h - d * e - b * g + c * f);
                v2 += x[j] * x[j] + y[j] * y[j] + w[j] * w[j];
                for (int l = 0; l < j; ++l) {
                    if (j - l != 3) {
                        R X = y[j] * w[l] - y[l] * w[j], Y = w[j] * x[l] - w[l] * x[j],
                          Z = x[j] * y[l] - x[l] * y[j];
                        v4 += X * X + Y * Y + Z * Z;
                    }
                }
            }
            out[i] = double(v2 * (alpha / 4));
            out[N + i] = double(v4 * (2 * alpha));
            out[2 * N + i] = sq(z.p[i]) / (2 * alpha);
        }
        for (int i = 0; i < M; ++i) {
            double e = z.e[i] / S;
            r[i] = std::sqrt(1 - e * e);
            loss[i] = (e * e) / (1 + r[i]);
        }
        for (int i = 0; i < M; ++i) {
            const auto v = face[i];
            double t = std::sin(wrap(curl(z.t, i)) * .5);
            out[3 * N + i] =
                J * (loss[v.a] + r[v.a] * (loss[v.b] + r[v.b] * (loss[v.c] + r[v.c] * loss[v.d])));
            out[6 * N + i] = 2 * J * t * t * r[v.a] * r[v.b] * r[v.c] * r[v.d];
        }
    }
    // Signed charge from U alone: four triangulations of six oriented tetrahedra.
    // On each simplex 1-|Y|^2 <= 3/4 max(1-U_i.U_j). Reject unsupported quadrature.
    void volume(double *out, double *summary) {
        need(!vol.empty(), "missing volume rules");
        double rmax = 0, maxk = 0, evaluations = 0;
        for (int i = 0; i < N; ++i) {
            for (int part = 0; part < 4; ++part) {
                double ans = 0;
                for (int x = 0; x < 6; ++x) {
                    Tet h = tet[24 * i + 6 * part + x];
                    const V a = z.u[h.i], y = z.u[h.j], c = z.u[h.k], d = z.u[h.l];
                    const double det = dot(normal(a, y - a, c - a), d - a);
                    if (det == 0.) {
                        continue;
                    }
                    double A = 1 - dot(a, y), B = 1 - dot(a, c), C = 1 - dot(a, d),
                           D = 1 - dot(y, c), E = 1 - dot(y, d), F = 1 - dot(c, d);
                    double r0 = .75 * max({0., A, B, C, D, E, F});
                    rmax = max(rmax, r0);
                    size_t id = 0;
                    while (id < vol.size() && r0 > vol[id].bound) {
                        ++id;
                    }
                    need(id < vol.size(), "volume quadrature bound");
                    const Rule &t = vol[id];
                    int end = t.k * t.k * t.k;
                    maxk = max(maxk, double(t.k));
                    evaluations += end;
                    double v[4] = {};
                    int l = 0;
                    for (; l + 3 < end; l += 4) {
                        for (int j = 0; j < 4; ++j) {
                            int m = l + j;
                            double Y = 1 - ((A * t.a[m] + B * t.b[m]) + (C * t.c[m] + D * t.d[m]) +
                                            (E * t.e[m] + F * t.f[m]));
                            v[j] += t.g[m] / (Y * Y);
                        }
                    }
                    double sum = (v[0] + v[1]) + (v[2] + v[3]);
                    for (; l < end; ++l) {
                        double Y = 1 - ((A * t.a[l] + B * t.b[l]) + (C * t.c[l] + D * t.d[l]) +
                                        (E * t.e[l] + F * t.f[l]));
                        sum += t.g[l] / (Y * Y);
                    }
                    ans += h.sign * det * sum;
                }
                out[part * N + i] = ans / (12 * pi * pi);
            }
        }
        summary[0] = rmax;
        summary[1] = maxk;
        summary[2] = evaluations;
    }
};
namespace fs = std::filesystem;
int integer(const std::string &value) {
    int i = 0;
    auto stop = value.data() + value.size();
    auto result = std::from_chars(value.data(), stop, i);
    need(result.ec == std::errc{} && result.ptr == stop, "invalid integer");
    return i;
}
double real(const std::string &value) {
    std::istringstream in(value);
    double x = 0;
    in >> std::noskipws >> x;
    need(!in.fail() && in.eof() && std::isfinite(x), "invalid step");
    return x;
}
// Wire format is little-endian binary64, even on a big-endian host.
void order_bytes(D &values) {
    std::uint16_t one = 1;
    if (*reinterpret_cast<unsigned char *>(&one) == 1) {
        return;
    }
    for (auto &d : values) {
        auto begin = reinterpret_cast<unsigned char *>(&d);
        std::reverse(begin, begin + sizeof(double));
    }
}
void save(const fs::path &file, D &values) {
    std::ofstream out(file, std::ios::binary);
    out.exceptions(std::ios::failbit | std::ios::badbit);
    order_bytes(values);
    out.write(reinterpret_cast<const char *>(values.data()),
              std::streamsize(values.size() * sizeof(double)));
    out.close();
    order_bytes(values);
}
struct Recorder {
    fs::path dest;
    std::ofstream log;
    D state, energy, charge, density;
    int sector;
    explicit Recorder(const fs::path &dir, int count, int degree)
        : dest(dir), log(dir / "frames.jsonl"), state(14 * count), energy(9 * count),
          charge(4 * count), density(2 * count), sector(degree) {
        log.exceptions(std::ios::failbit | std::ios::badbit);
        log << std::setprecision(std::numeric_limits<double>::max_digits10);
    }
    void frame(Grid &grid, int step, const Window &window) {
        const int N = grid.N;
        double info[3] = {};
        grid.z.write(state.data());
        grid.energy(energy.data());
        grid.volume(charge.data(), info);
        std::fill(density.begin(), density.end(), 0.);
        // Each star contributes to eight primal vertices; each face contributes to four.
        for (int i = 0; i < N; ++i) {
            double star = (energy[i] + energy[N + i] + energy[2 * N + i]) / 8;
            for (int mask = 0; mask < 8; ++mask) {
                int j = i;
                for (int a = 0; a < 3; ++a) {
                    if (mask & (1 << a)) {
                        j = grid.near[j][a];
                    }
                }
                density[N + j] += star;
            }
            for (int a = 0; a < 3; ++a) {
                int e = a * N + i;
                int u = grid.near[i][(a + 1) % 3], v = grid.near[i][(a + 2) % 3],
                    w = grid.near[u][(a + 2) % 3];
                double face = (energy[3 * N + e] + energy[6 * N + e]) / 4;
                for (int j : {i, u, v, w}) {
                    density[N + j] += face;
                }
            }
        }
        double gauss_error = 0, clock_error = 0;
        long double total = 0, signed_charge = 0;
        for (int i = 0; i < N; ++i) {
            for (int a = 0; a < 4; ++a) {
                density[i] += charge[a * N + i] / 4;
            }
            double divergence = 0;
            for (int a = 0; a < 3; ++a) {
                int e = a * N + i;
                divergence += grid.z.e[e] - grid.z.e[a * N + grid.near[i][a + 3]];
                double x = grid.z.e[e] / S, r = std::sqrt(1 - x * x);
                double re = r * std::cos(grid.z.t[e]), im = r * std::sin(grid.z.t[e]);
                clock_error = max(clock_error, abs(x * x + re * re + im * im - 1));
            }
            need(std::isfinite(density[i]) && std::isfinite(density[N + i]) && density[N + i] >= 0,
                 "invalid readout");
            gauss_error = max(gauss_error, abs(divergence / q - density[i] + double(sector) / N));
            total += density[N + i];
            signed_charge += density[i];
        }
        std::string suffix = std::to_string(step) + ".bin";
        save(dest / ("state-" + suffix), state);
        save(dest / ("density-" + suffix), density);
        const Stats &s = window.worst;
        log << "{\"step\":" << step << ",\"energy\":" << double(total)
            << ",\"charge\":" << double(signed_charge) << ",\"gauss_inf\":" << gauss_error
            << ",\"bloch_inf\":" << clock_error << ",\"max_volume_order\":" << info[1]
            << ",\"window\":{\"min_dot\":" << s.mindot << ",\"max_p\":" << s.maxp
            << ",\"max_E\":" << s.maxe << ",\"max_phi\":" << s.maxphi
            << ",\"unit_error\":" << s.norm << ",\"tangent_error\":" << s.tan
            << ",\"branch\":" << s.branch << ",\"lift\":" << s.lift
            << ",\"triangle_radius\":" << s.rtri << ",\"W_residual\":" << s.field_err
            << ",\"T_residual\":" << s.end_err << ",\"magnetic_impulse\":" << s.lmax
            << ",\"current_impulse\":" << s.imax << ",\"electric_reaction\":" << s.eimp
            << ",\"angle_increment\":" << s.maxdth << ",\"max_iterations\":["
            << window.iterations[0] << "," << window.iterations[1] << "," << window.iterations[2]
            << "]}}\n"
            << std::flush;
    }
};
int run(int argc, char **argv) {
    const std::string usage =
        "usage: solver_v2 n steps h K sector input.bin NEW_DIRECTORY [--control-no-L]";
    if (argc == 2 && std::string(argv[1]) == "--help") {
        std::cout << usage << '\n';
        return 0;
    }
    bool omit = argc == 9 && std::string(argv[8]) == "--control-no-L";
    need(argc == 8 || omit, usage.c_str());
    const int n = integer(argv[1]), steps = integer(argv[2]), K = integer(argv[4]),
              sector = integer(argv[5]);
    const double h = real(argv[3]);
    // The largest flat index is the 24-tetrahedron array. Check before multiplication.
    need(n >= 3 && n <= INT_MAX / 24 / n / n, "grid dimension out of index range");
    const int N = n * n * n;
    need(steps >= 0 && steps < INT_MAX && K > 0 && abs(h) <= .01 &&
             abs(h) >= std::numeric_limits<double>::min() && sector >= -N && sector <= N,
         "invalid run parameters");
    fs::path input(argv[6]), dir(argv[7]);
    need(fs::is_regular_file(input) && fs::file_size(input) == 14ULL * N * sizeof(double),
         "bad input size");
    need(!fs::exists(dir), "output directory already exists");
    Grid grid(n);
    {
        D packed(14 * N);
        std::ifstream in(input, std::ios::binary);
        in.exceptions(std::ios::failbit | std::ios::badbit);
        in.read(reinterpret_cast<char *>(packed.data()),
                std::streamsize(packed.size() * sizeof(double)));
        order_bytes(packed);
        for (double x : packed) {
            need(std::isfinite(x), "non-finite input");
        }
        grid.z.read(packed.data());
    }
    Window window;
    grid.chart(window.worst);
    need(fs::create_directory(dir), "cannot create output directory");
    Recorder record(dir, N, sector);
    record.frame(grid, 0, window);
    window = Window{};
    for (int i = 1; i <= steps; ++i) {
        try {
            window.add(grid.step(h, omit));
            if (i % K == 0 || i == steps) {
                record.frame(grid, i, window);
                window = Window{};
            }
        } catch (const std::exception &e) {
            throw std::runtime_error("step " + std::to_string(i) + ": " + e.what());
        }
    }
    record.log.close();
    // Consumers require the final receipt. An interrupted directory is never a completed run.
    std::ofstream receipt(dir / "complete.json");
    receipt.exceptions(std::ios::failbit | std::ios::badbit);
    receipt << std::setprecision(std::numeric_limits<double>::max_digits10)
            << "{\"format\":1,\"n\":" << n << ",\"steps\":" << steps << ",\"h\":" << h
            << ",\"every\":" << K << ",\"sector\":" << sector
            << ",\"control_no_L\":" << (omit ? "true" : "false") << "}\n";
    receipt.close();
    return 0;
}
} // namespace pcu
int main(int argc, char **argv) {
    try {
        std::locale::global(std::locale::classic());
        return pcu::run(argc, argv);
    } catch (const std::exception &e) {
        std::cerr << "solver_v2: " << e.what() << '\n';
        return 1;
    }
}
