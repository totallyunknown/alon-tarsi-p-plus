// The point evaluator of Theorem A.4 modulo a run-time modulus (evaluator.h).
#include "evaluator.h"

#include <numeric>
#include <stdexcept>
#include <string>

namespace pplus7 {

const char *statusText(PointStatus s) {
    switch (s) {
    case PointStatus::Ok:
        return "ok";
    case PointStatus::ZeroDenominator:
        return "degenerate point: 1 + 36 z = 0 mod p";
    case PointStatus::HighOrder:
        return "degenerate point: action terms of order >= 5 in z";
    case PointStatus::Singular:
        return "degenerate point: overlap matrix [[GP, I], [-I, -z GQ]] singular mod p";
    case PointStatus::Shape:
        return "action term of unexpected shape";
    }
    return "?";
}

int statusCode(PointStatus s) {
    switch (s) {
    case PointStatus::Ok:
        return 0;
    case PointStatus::ZeroDenominator:
    case PointStatus::HighOrder:
        return 10;
    case PointStatus::Singular:
        return 2;
    case PointStatus::Shape:
        return 3;
    }
    return 1;
}

namespace {
Montgomery checkedField(uint64_t p) {
    if (p <= 7 || p >> 62 || std::gcd(p, (uint64_t)210) != 1)
        throw std::invalid_argument(
            "pplus7: the modulus must be below 2^62 and have no prime factor <= 7 (got " + std::to_string(p) +
            ")");
    return Montgomery(p);
}
}  // namespace

PointEvaluator::PointEvaluator(uint64_t p) : F_(checkedField(p)), PT_(F_, pplus7Template()) {
    maskTables();  // build the tables outside the timed evaluations
}

PointStatus PointEvaluator::eval(uint64_t z, const uint64_t *rad, uint64_t *C) const {
    const uint64_t zm = F_.to(z);
    uint64_t radm[kRadii];
    for (int j = 0; j < kRadii; j++)
        radm[j] = F_.to(rad[j]);
    Mat GP, GQ;
    std::vector<ATerm> terms;
    BuildStatus bs;
    {
        bs = buildPoint(F_, PT_, zm, radm, GP, GQ, terms);
    }
    if (bs == BuildStatus::ZeroDenominator)
        return PointStatus::ZeroDenominator;
    if (bs == BuildStatus::HighOrder)
        return PointStatus::HighOrder;
    KernelStatus ks;
    {
        ks = kernel(F_, zm, GP, GQ, terms, C);
    }
    if (ks == KernelStatus::Singular)
        return PointStatus::Singular;
    if (ks == KernelStatus::Shape)
        return PointStatus::Shape;
    return PointStatus::Ok;
}

}  // namespace pplus7
