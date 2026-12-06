#pragma once
// Montgomery arithmetic modulo an odd number p < 2^62 (R = 2^64). Every value is kept in Montgomery form
// x R mod p; to() and from() convert. All operations are exact arithmetic in Z/pZ: the 128-bit product a b <
// p^2 < 2^124 and the REDC sum a b + m p < 2^126 cannot overflow, and sums of two residues stay below 2^63.
// The modulus is a prime for the point evaluator and a product of target primes for the lanes of the family
// run; the arithmetic is the same.
#include <cstdint>
#include <stdexcept>

typedef unsigned __int128 u128;

struct Montgomery {
    uint64_t p = 0;
    uint64_t pinv = 0;  // -p^-1 mod 2^64
    uint64_t r2 = 0;    // 2^128 mod p
    uint64_t one = 0;   // 1 in Montgomery form = 2^64 mod p

    Montgomery() = default;
    explicit Montgomery(uint64_t prime) : p(prime) {
        if (prime < 3 || !(prime & 1) || prime >> 62)
            throw std::runtime_error("Montgomery: modulus must be odd and below 2^62");
        uint64_t x = 1;  // Newton iteration for p^-1 mod 2^64: each step doubles the correct bits
        for (int i = 0; i < 7; i++)
            x *= 2 - p * x;
        pinv = 0 - x;
        u128 r = ((u128)1 << 64) % p;
        one = (uint64_t)r;
        r2 = (uint64_t)((r * r) % p);
    }
    inline uint64_t redc(u128 t) const {
        uint64_t m = (uint64_t)t * pinv;
        uint64_t r = (uint64_t)((t + (u128)m * p) >> 64);
        return r >= p ? r - p : r;
    }
    inline uint64_t mul(uint64_t a, uint64_t b) const { return redc((u128)a * b); }
    inline uint64_t to(uint64_t a) const { return mul(a % p, r2); }
    inline uint64_t from(uint64_t a) const { return redc(a); }
    inline uint64_t add(uint64_t a, uint64_t b) const {
        uint64_t s = a + b;
        return s >= p ? s - p : s;
    }
    inline uint64_t sub(uint64_t a, uint64_t b) const { return a >= b ? a - b : a + p - b; }
    inline uint64_t neg(uint64_t a) const { return a ? p - a : 0; }
};
