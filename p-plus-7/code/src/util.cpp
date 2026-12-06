// Helpers of the command line tool (util.h).
#include "util.h"

#include <chrono>
#include <cstdio>
#include <mutex>
#include <unistd.h>

namespace {
uint64_t mulMod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((unsigned __int128)a * b % m);
}
uint64_t powMod64(uint64_t b, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    b %= m;
    while (e) {
        if (e & 1)
            r = mulMod64(r, b, m);
        b = mulMod64(b, b, m);
        e >>= 1;
    }
    return r;
}

// sign and digits of a decimal integer; false if s is not "-?[0-9]+"
bool splitDecimal(const std::string &s, bool &negative, size_t &first) {
    negative = !s.empty() && s[0] == '-';
    first = negative ? 1 : 0;
    if (first >= s.size())
        return false;
    for (size_t i = first; i < s.size(); i++)
        if (s[i] < '0' || s[i] > '9')
            return false;
    return true;
}

// magnitude of the digits s[first..], false above `limit`
bool magnitude(const std::string &s, size_t first, unsigned __int128 limit, unsigned __int128 &v) {
    v = 0;
    for (size_t i = first; i < s.size(); i++) {
        v = v * 10 + (unsigned)(s[i] - '0');
        if (v > limit)
            return false;
    }
    return true;
}
}  // namespace

bool isPrime64(uint64_t n) {
    static const uint64_t bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    if (n < 2)
        return false;
    for (uint64_t q : bases)
        if (n % q == 0)
            return n == q;
    uint64_t d = n - 1;
    int s = 0;
    while (!(d & 1)) {
        d >>= 1;
        s++;
    }
    for (uint64_t a : bases) {
        uint64_t x = powMod64(a, d, n);
        if (x == 1 || x == n - 1)
            continue;
        bool composite = true;
        for (int i = 1; i < s && composite; i++) {
            x = mulMod64(x, x, n);
            composite = x != n - 1;
        }
        if (composite)
            return false;
    }
    return true;
}

bool decimalResidue(const std::string &s, uint64_t m, uint64_t &r) {
    bool neg;
    size_t first;
    if (m == 0 || !splitDecimal(s, neg, first))
        return false;
    unsigned __int128 v = 0;  // Horner modulo m: v < m < 2^64, so v * 10 + 9 < 2^68
    for (size_t i = first; i < s.size(); i++)
        v = (v * 10 + (unsigned)(s[i] - '0')) % m;
    r = (uint64_t)v;
    if (neg && r)
        r = m - r;
    return true;
}

bool decimalU64(const std::string &s, uint64_t &v) {
    bool neg;
    size_t first;
    unsigned __int128 x;
    if (!splitDecimal(s, neg, first) || !magnitude(s, first, ~(uint64_t)0, x))
        return false;
    if (neg && x)
        return false;
    v = (uint64_t)x;
    return true;
}

bool decimalI64(const std::string &s, long long &v) {
    bool neg;
    size_t first;
    unsigned __int128 x;
    const unsigned __int128 lim = (unsigned __int128)1 << 63;
    if (!splitDecimal(s, neg, first) || !magnitude(s, first, neg ? lim : lim - 1, x))
        return false;
    v = neg ? (long long)(0 - (uint64_t)x) : (long long)(uint64_t)x;
    return true;
}

// ---- progress line

namespace {
std::atomic<bool> gLive{isatty(2) != 0};
std::mutex gMx;
double nowSeconds() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
std::string duration(double sec) {
    char buf[64];
    if (sec < 60)
        snprintf(buf, sizeof buf, "%.1f s", sec);
    else if (sec < 3600)
        snprintf(buf, sizeof buf, "%dm %02ds", (int)sec / 60, (int)sec % 60);
    else
        snprintf(buf, sizeof buf, "%dh %02dm", (int)sec / 3600, ((int)sec / 60) % 60);
    return buf;
}
}  // namespace

void setProgressLive(bool on) {
    gLive = on;
}

Progress::Progress(std::string name, long total)
    : name_(std::move(name)), total_(total), start_(nowSeconds()), lastPrint_(start_) {}

void Progress::tick() {
    const long done = ++done_;
    if (!gLive)
        return;
    double now = nowSeconds(), last = lastPrint_;
    if (now - last < 2.0 || now - start_ < 1.0 || !lastPrint_.compare_exchange_strong(last, now))
        return;
    std::string text =
        name_ + ": " + std::to_string(done) + (total_ > 0 ? " / " + std::to_string(total_) : "");
    if (total_ > 0 && done > 0 && done < total_)
        text += ", about " + duration((now - start_) / done * (total_ - done)) + " left";
    std::lock_guard<std::mutex> lk(gMx);
    fprintf(stderr, "  . %s\n", text.c_str());
    printed_ = true;
}

Progress::~Progress() {
    if (printed_ && gLive) {
        std::lock_guard<std::mutex> lk(gMx);
        fprintf(stderr, "  . %s: done, %ld in %s\n", name_.c_str(), done_.load(),
                duration(nowSeconds() - start_).c_str());
    }
}
