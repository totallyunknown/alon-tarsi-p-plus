// pplus7-point z r0 r1 r2 r3 [--prime P] [--check FILE] [--lanes L]: the point evaluator of Theorem A.4 at
// one point of F_p, or at every point of a check file (lines "tag z r0 r1 r2 r3 | c0 ... c7", '#' comments)
// compared with the stored values.
#include "args.h"
#include "evaluator.h"
#include "lanekernel.h"

#include <array>
#include <chrono>
#include <cstdio>
#include <fstream>
#include <sstream>

namespace {

uint64_t residue(const std::string &s, uint64_t p) {
    uint64_t r;
    if (!decimalResidue(s, p, r))
        throw UsageError("pplus7-point: not an integer: '" + s + "'");
    return r;
}

uint64_t parsePrime(const std::string &s) {
    uint64_t v;
    if (!decimalU64(s, v) || v == 0)
        throw UsageError("pplus7-point: --prime must be a positive integer below 2^64");
    return v;
}

long long signedValue(const std::string &s) {
    long long v;
    if (!decimalI64(s, v))
        throw UsageError("pplus7-point: not a 64-bit integer: '" + s + "'");
    return v;
}

double secondsSince(std::chrono::steady_clock::time_point t0) {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
}

int runCheck(const pplus7::PointEvaluator &ev, const std::string &path) {
    std::ifstream in(path);
    if (!in)
        throw std::runtime_error("pplus7-point: cannot read " + path);
    const uint64_t p = ev.prime();
    std::string line;
    int lines = 0, equal = 0, failed = 0;
    double total = 0;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#')
            continue;
        const size_t bar = line.find('|');
        if (bar == std::string::npos)
            throw std::runtime_error("pplus7-point: line without '|': " + line);
        std::istringstream left(line.substr(0, bar)), right(line.substr(bar + 1));
        std::string tag, w[5];
        if (!(left >> tag >> w[0] >> w[1] >> w[2] >> w[3] >> w[4]))
            throw std::runtime_error("pplus7-point: bad point: " + line);
        std::string e[8];
        for (auto &x : e)
            if (!(right >> x))
                throw std::runtime_error("pplus7-point: expected 8 values: " + line);
        const uint64_t z = residue(w[0], p);
        uint64_t rad[4], expect[8], C[8];
        for (int j = 0; j < 4; j++)
            rad[j] = residue(w[1 + j], p);
        for (int d = 0; d < 8; d++)
            expect[d] = residue(e[d], p);
        const auto t0 = std::chrono::steady_clock::now();
        const pplus7::PointStatus st = ev.eval(z, rad, C);
        const double s = secondsSince(t0);
        total += s;
        lines++;
        if (st != pplus7::PointStatus::Ok) {
            failed++;
            printf("%s: %s (%.3f s)\n", tag.c_str(), pplus7::statusText(st), s);
            continue;
        }
        int same = 0;
        for (int d = 0; d < 8; d++)
            same += C[d] == expect[d];
        if (same == 8) {
            equal++;
            printf("%s: equal (%.3f s)\n", tag.c_str(), s);
        } else {
            failed++;
            printf("%s: DIFFERS in %d of 8 (%.3f s)\n  got     ", tag.c_str(), 8 - same, s);
            for (int d = 0; d < 8; d++)
                printf(" %llu", (unsigned long long)C[d]);
            printf("\n  expected");
            for (int d = 0; d < 8; d++)
                printf(" %llu", (unsigned long long)expect[d]);
            printf("\n");
        }
    }
    printf("check p = %llu: %d points, %d equal, %d not; %.3f s per point\n", (unsigned long long)p, lines,
           equal, failed, lines ? total / lines : 0.0);
    return failed ? 3 : 0;
}

// --lanes L: the point for the prime P and the L - 1 next primes below it in one pass, each lane compared
// with the single-prime evaluator
template <int L> int runLanes(uint64_t p0, const long long *v, int reps) {
    std::array<uint64_t, L> primes;
    uint64_t q = p0;
    for (int j = 0; j < L; j++) {
        while (!isPrime64(q))
            q--;
        primes[j] = q--;
    }
    pplus7::LanePointEvaluator<L> lev(primes);
    std::array<pplus7::PointStatus, L> st;
    std::array<std::array<uint64_t, 8>, L> C;
    auto t0 = std::chrono::steady_clock::now();
    for (int r = 0; r < reps; r++)
        lev.eval(v[0], v + 1, st, C);
    const double tl = secondsSince(t0) / reps;
    double ts = 0;
    int bad = 0;
    for (int j = 0; j < L; j++) {
        pplus7::PointEvaluator ev(primes[j]);
        uint64_t z = pplus7::fromSigned(Montgomery(primes[j]), v[0]), rad[4], Cs[8];
        z = Montgomery(primes[j]).from(z);
        for (int k = 0; k < 4; k++)
            rad[k] = Montgomery(primes[j]).from(pplus7::fromSigned(Montgomery(primes[j]), v[1 + k]));
        const auto t1 = std::chrono::steady_clock::now();
        const pplus7::PointStatus s1 = ev.eval(z, rad, Cs);
        ts += secondsSince(t1);
        bool same = s1 == st[j];
        if (same && s1 == pplus7::PointStatus::Ok)
            for (int d = 0; d < 8; d++)
                same &= Cs[d] == C[j][d];
        if (!same) {
            bad++;
            printf("lane %d (p = %llu): DIFFERS from the single-prime evaluator\n", j,
                   (unsigned long long)primes[j]);
        }
    }
    printf("lanes %d, primes %llu .. %llu: %d of %d lanes equal; lane pass %.3f s (%.4f s per point-prime), "
           "single "
           "%.4f s per point-prime, speedup %.2f\n",
           L, (unsigned long long)primes[L - 1], (unsigned long long)primes[0], L - bad, L, tl, tl / L,
           ts / L, ts / tl);
    return bad ? 3 : 0;
}

}  // namespace

int cmdPplus7Point(const Args &args) {
    const uint64_t p = parsePrime(args.str("prime"));
    pplus7::gWeyl = !args.flag("no-weyl");
    if (args.given("lanes")) {
        static const char *nm[5] = {"z", "r0", "r1", "r2", "r3"};
        long long v[5];
        for (int i = 0; i < 5; i++)
            v[i] = signedValue(args.str(nm[i]));
        const int L = std::stoi(args.str("lanes")), reps = std::stoi(args.str("reps"));
        switch (L) {
        case 1:
            return runLanes<1>(p, v, reps);
        case 2:
            return runLanes<2>(p, v, reps);
        case 4:
            return runLanes<4>(p, v, reps);
        case 8:
            return runLanes<8>(p, v, reps);
        case 16:
            return runLanes<16>(p, v, reps);
        }
        throw UsageError("pplus7-point: --lanes must be 1, 2, 4, 8 or 16");
    }
    pplus7::PointEvaluator ev(p);
    if (args.given("check"))
        return runCheck(ev, args.str("check"));
    static const char *names[5] = {"z", "r0", "r1", "r2", "r3"};
    uint64_t v[5];
    for (int i = 0; i < 5; i++) {
        if (!args.given(names[i]))
            throw UsageError(std::string("pplus7-point: missing ") + names[i] + " (or give --check FILE)");
        v[i] = residue(args.str(names[i]), p);
    }
    printf("pplus7-point p = %llu, z = %llu, radii = %llu %llu %llu %llu\n", (unsigned long long)p,
           (unsigned long long)v[0], (unsigned long long)v[1], (unsigned long long)v[2],
           (unsigned long long)v[3], (unsigned long long)v[4]);
    uint64_t C[8];
    const auto t0 = std::chrono::steady_clock::now();
    const pplus7::PointStatus st = ev.eval(v[0], v + 1, C);
    const double s = secondsSince(t0);
    if (st != pplus7::PointStatus::Ok) {
        printf("%s\nseconds %.3f\n", pplus7::statusText(st), s);
        return pplus7::statusCode(st);
    }
    printf("C");
    for (int d = 0; d < 8; d++)
        printf(" %llu", (unsigned long long)C[d]);
    printf("\nseconds %.3f\n", s);
    return 0;
}
