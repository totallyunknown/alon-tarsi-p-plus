// Independent check of the row data of the point evaluator against Lemma 2.8 of Part I.
//
// The evaluator builds its template (src/template.cpp) by enumerating all set partitions of I = {0, ..., 7} and
// restricting to the canonical layer. This program builds the same data a second way, from the closed row
// formula of Part I, Lemma 2.8: one row for each set of pairwise disjoint non-pair blocks B_1, ..., B_k whose complement C
// is a union of canonical pairs, with coefficient
//     Q:  s(B_1, ..., B_k; C) prod_(q in C) r_q,
//     P~: -prod_i m_|B_i| (-1)^(|C|/2) s(B_1, ..., B_k; C) prod_(q in C) r_q,      m_k = (-1)^(k-1) (k-1)!,
// where s is the sign of the word B_1, ..., B_k, C (each block and C increasing). The blocks are listed in a
// different fixed order than in the evaluator (by size, then by smallest element), which also checks that the
// final coefficients do not depend on that order. The rows are then put into the evaluator's conventions
// (src/template.h): odd variables reordered into the action order (singletons {1}..{7}, then the three- and
// five-element sets by increasing bit mask), high even blocks numbered by increasing bit mask, radius exponents,
// the order a_L = (s + f)/2 - 1 resp. a_R = (s - f)/2 + 1 - h of Lemma A.1 and the right sign (-1)^((s+f)/2), and
// the exclusions of Section 3.1 (whole block, seven-element blocks, singleton {0}). Every entry of the three
// parts XB (bosonic data), XF (fermion bilinears) and ROWS (singleton rows) is compared with the template.
//
// Build (from code/):  c++ -O2 -std=c++17 -Isrc check/rowcheck.cpp src/template.cpp -o rowcheck
// Output: counts per part and the number of mismatches; exit code 0 iff there is none.
#include "template.h"

#include <algorithm>
#include <cstdio>
#include <map>
#include <string>
#include <tuple>
#include <vector>

using namespace pplus7;

static const int n = 8, kFullSet = 255;

static long long mcoef(int k) {  // m_k = (-1)^(k-1) (k-1)!
    long long f = 1;
    for (int t = 2; t <= k - 1; t++) f *= t;
    return ((k - 1) % 2) ? -f : f;
}
static int permSign(const std::vector<int> &w) {
    int inv = 0;
    for (size_t i = 0; i < w.size(); i++)
        for (size_t j = i + 1; j < w.size(); j++) inv += w[i] > w[j];
    return (inv & 1) ? -1 : 1;
}
// block order used here: by size, then by smallest element, then by mask
static bool blockLess(int a, int b) {
    int pa = __builtin_popcount(a), pb = __builtin_popcount(b);
    if (pa != pb) return pa < pb;
    int la = __builtin_ctz(a), lb = __builtin_ctz(b);
    if (la != lb) return la < lb;
    return a < b;
}
// all set partitions of the set U into blocks of size != 2
static void partitionsNoPair(int U, std::vector<int> &cur, std::vector<std::vector<int>> &out) {
    if (!U) { out.push_back(cur); return; }
    const int low = U & -U, rest = U ^ low;
    for (int sub = rest;; sub = (sub - 1) & rest) {
        const int B = low | sub;
        if (__builtin_popcount(B) != 2) {
            cur.push_back(B);
            partitionsNoPair(U ^ B, cur, out);
            cur.pop_back();
        }
        if (!sub) break;
    }
}

struct Row { std::vector<int> blocks; int C; long long cq, cp; };

int main() {
    // evaluator numbering
    std::map<int, int> highIdx, oddIdx;
    {
        int h = 0, o = 7;
        for (int b = 1; b < 256; b++) {
            const int pc = __builtin_popcount(b);
            if (pc == 4 || pc == 6) highIdx[b] = h++;
            if (pc == 3 || pc == 5) oddIdx[b] = o++;
        }
        for (int a = 1; a <= 7; a++) oddIdx[1 << a] = a - 1;
        if (h != kHighEven || o != kActionVars) { std::printf("numbering mismatch\n"); return 2; }
    }
    // rows by Part I, Lemma 2.8
    std::vector<Row> rows;
    for (int cs = 0; cs < 16; cs++) {  // set of canonical pairs in C
        int C = 0;
        for (int q = 0; q < 4; q++) if (cs >> q & 1) C |= 3 << (2 * q);
        const int U = kFullSet ^ C;
        std::vector<std::vector<int>> parts;
        std::vector<int> cur;
        partitionsNoPair(U, cur, parts);
        for (auto bl : parts) {
            std::sort(bl.begin(), bl.end(), blockLess);
            std::vector<int> word;
            for (int B : bl) for (int j = 0; j < n; j++) if (B >> j & 1) word.push_back(j);
            for (int j = 0; j < n; j++) if (C >> j & 1) word.push_back(j);
            const int s = permSign(word);
            long long prodm = 1;
            for (int B : bl) prodm *= mcoef(__builtin_popcount(B));
            const int halfC = __builtin_popcount(C) / 2;
            Row r;
            r.blocks = bl; r.C = C; r.cq = s;
            r.cp = -prodm * ((halfC % 2) ? -1 : 1) * s;
            rows.push_back(r);
        }
    }
    // reference data in the evaluator's conventions
    typedef std::tuple<int, int, int, int, std::string> KB;  // side, kind, i, j, exponents
    typedef std::tuple<int, int, int, std::string> KF;       // side, i, j, exponents
    typedef std::tuple<int, std::vector<int>, int, std::string, int, int> KR;  // side, idx, big, exps, power, zsgn
    std::map<KB, long long> refB; std::map<KF, long long> refF; std::map<KR, long long> refR;
    auto expKey = [](const int *e) { std::string k; for (int j = 0; j < kRadii; j++) k += std::to_string(e[j]) + ","; return k; };
    for (auto &r : rows) {
        bool whole = false, seven = false, single0 = false;
        int s0 = 0, f = 0, nbig = 0, big = -1;
        std::vector<int> high, oddB;
        for (int B : r.blocks) {
            const int pc = __builtin_popcount(B);
            if (B == kFullSet) whole = true;
            if (pc == 7) seven = true;
            if (B == 1) single0 = true;
            if (pc == 1 && B != 1) s0++;
            if (pc == 3 || pc == 5) f++;
            if (pc == 4 || pc == 6) { nbig++; high.push_back(highIdx[B]); }
            if (pc % 2) oddB.push_back(B);
        }
        if (whole || seven || single0) continue;
        int e[kRadii] = {0, 0, 0, 0};
        for (int q = 0; q < 4; q++) if (r.C >> (2 * q) & 3) e[q] = 1;
        for (int side = 0; side < 2; side++) {
            const long long c0 = side ? r.cq : r.cp;
            if (c0 == 0) continue;
            // reorder the odd variables (listed in this program's block order) into the action order
            std::vector<int> idx;
            for (int B : oddB) idx.push_back(oddIdx[B]);
            const long long c = c0 * permSign(idx);
            std::vector<int> sidx = idx;
            std::sort(sidx.begin(), sidx.end());
            if (oddB.empty()) {  // XB
                std::sort(high.begin(), high.end());
                const int kind = (int)high.size();
                if (kind > 2) { std::printf("unexpected bosonic row\n"); return 2; }
                refB[KB(side, kind, kind > 0 ? high[0] : -1, kind > 1 ? high[1] : -1, expKey(e))] += c;
            } else if (s0 == 0) {  // XF: two odd blocks of size 3 or 5, no high boson
                if (oddB.size() != 2 || nbig) { std::printf("unexpected fermion row\n"); return 2; }
                refF[KF(side, sidx[0] - 7, sidx[1] - 7, expKey(e))] += c;
            } else {  // singleton row
                if (nbig > 1 || f > 2) { std::printf("unexpected singleton row\n"); return 2; }
                if (nbig) big = high[0] + kHighEven * side;
                const int power = side == 0 ? (s0 + f) / 2 - 1 : (s0 - f) / 2 + 1 - nbig;
                const int zsgn = side ? ((((s0 + f) / 2) & 1) ? -1 : 1) : 0;
                std::vector<int> bits;
                for (int i : sidx) bits.push_back(i + side * kActionVars);
                refR[KR(side, bits, big, expKey(e), power, zsgn)] += c;
            }
        }
    }
    // the evaluator's template
    const Template &T = pplus7Template();
    std::map<KB, long long> tB; std::map<KF, long long> tF; std::map<KR, long long> tR;
    for (int side = 0; side < 2; side++) {
        for (auto &b : T.xb[side]) {
            int i = b.i, j = b.j;
            if (b.kind == 2 && i > j) std::swap(i, j);
            tB[KB(side, b.kind, i, j, expKey(b.e))] += b.c;
        }
        for (auto &x : T.xf[side]) tF[KF(side, x.i, x.j, expKey(x.e))] += x.c;
    }
    for (auto &r : T.rows) {
        std::vector<int> bits(r.idx.begin(), r.idx.end());
        tR[KR(r.side, bits, r.big, expKey(r.e), r.power, r.zsgn)] += r.c;
    }
    auto compare = [](const char *name, auto &ref, auto &tem) {
        int bad = 0, nz = 0;
        for (auto &kv : ref) { if (kv.second) nz++; auto it = tem.find(kv.first); long long v = it == tem.end() ? 0 : it->second; if (v != kv.second) bad++; }
        for (auto &kv : tem) if (!ref.count(kv.first) && kv.second) bad++;
        std::printf("%-5s Part I, Lemma 2.8: %6d entries, template: %6zu entries, mismatches: %d\n", name, nz, tem.size(), bad);
        return bad;
    };
    int bad = compare("XB", refB, tB) + compare("XF", refF, tF) + compare("ROWS", refR, tR);
    std::printf("rows of Part I, Lemma 2.8 enumerated: %zu; %s\n", rows.size(), bad ? "MISMATCH" : "all entries agree");
    return bad ? 1 : 0;
}
