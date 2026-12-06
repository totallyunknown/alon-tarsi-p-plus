#pragma once
// Small helpers of the command line tool: primality of 64-bit numbers (for --lanes), decimal parsing without
// a big-integer library, a progress line on stderr, and the usage error.
#include <atomic>
#include <cstdint>
#include <stdexcept>
#include <string>

// error in the command line: printed without the "Error:" prefix, exit code 1
struct UsageError : std::runtime_error {
    using std::runtime_error::runtime_error;
};

// deterministic Miller-Rabin with the bases 2, 3, ..., 37 (correct for every n < 3.3 * 10^24, so for all
// 64-bit numbers)
bool isPrime64(uint64_t n);

// Decimal integers: an optional '-' followed by digits, of any length. False if s is not of that form or the
// value does not fit.
// the residue of s in [0, m) (floor remainder, also for negative s)
bool decimalResidue(const std::string &s, uint64_t m, uint64_t &r);
// 0 <= s < 2^64
bool decimalU64(const std::string &s, uint64_t &v);
// -2^63 <= s < 2^63
bool decimalI64(const std::string &s, long long &v);

// progress of a long loop on stderr: at most every 2 s, with an estimate of the rest; tick() from any thread.
// Shown when stderr is a terminal (or after setProgressLive(true), option --live); off with --quiet.
void setProgressLive(bool on);
class Progress {
  public:
    Progress(std::string name, long total);
    ~Progress();
    void tick();

  private:
    std::string name_;
    long total_;
    std::atomic<long> done_{0};
    double start_;
    std::atomic<double> lastPrint_;
    std::atomic<bool> printed_{false};
};
