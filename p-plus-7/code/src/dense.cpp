// Dense linear algebra of the fermion step over Z/m: inverse and Pfaffian of the base fermion matrix M_0. The
// pivots are units, so for a composite m (a product of target primes) the results reduce to those modulo each
// factor. When a column has no unit (each entry vanishes modulo some factor), rows are added to the pivot row
// until it is a unit (for the Pfaffian rows and columns together, a congruence with determinant 1); only if
// that fails the matrix is reported as singular and the caller evaluates the factors one by one.
#include "kernel.h"

namespace pplus7 {

namespace {
uint64_t gcdModulus(const Montgomery &F, uint64_t a) {
    uint64_t x = F.from(a), y = F.p;
    while (y) {
        const uint64_t t = x % y;
        x = y, y = t;
    }
    return x;
}
}  // namespace

bool invertMatrix(const Montgomery &F, Mat A, Mat &B) {
    const int n = (int)A.size();
    B.assign(n, std::vector<uint64_t>(n, 0));
    for (int i = 0; i < n; i++)
        B[i][i] = F.one;
    std::vector<int> nzA, nzB;  // nonzero columns of the pivot row
    for (int i = 0; i < n; i++) {
        int j = i;
        while (j < n && !isUnit(F, A[j][i]))
            j++;
        if (j == n) {  // no unit in the column: add rows below to row i until A[i][i] is a unit
            uint64_t g = gcdModulus(F, A[i][i]);
            for (int r = i + 1; r < n && g != 1; r++) {
                if (!A[r][i])
                    continue;
                const uint64_t gc = gcdModulus(F, F.add(A[i][i], A[r][i]));
                if (gc < g) {
                    for (int k = 0; k < n; k++) {
                        A[i][k] = F.add(A[i][k], A[r][k]);
                        B[i][k] = F.add(B[i][k], B[r][k]);
                    }
                    g = gc;
                }
            }
            if (g != 1)
                return false;
            j = i;
        }
        std::swap(A[i], A[j]);
        std::swap(B[i], B[j]);
        const uint64_t iv = inverse(F, A[i][i]);
        nzA.clear(), nzB.clear();
        for (int k = 0; k < n; k++) {
            A[i][k] = F.mul(A[i][k], iv);
            B[i][k] = F.mul(B[i][k], iv);
            if (A[i][k])
                nzA.push_back(k);
            if (B[i][k])
                nzB.push_back(k);
        }
        for (int r = 0; r < n; r++)
            if (r != i && A[r][i]) {
                const uint64_t f = A[r][i];
                for (int k : nzA)
                    A[r][k] = F.sub(A[r][k], F.mul(f, A[i][k]));
                for (int k : nzB)
                    B[r][k] = F.sub(B[r][k], F.mul(f, B[i][k]));
            }
    }
    return true;
}

uint64_t pfaffian(const Montgomery &F, Mat A) {
    const int n = (int)A.size();
    uint64_t ans = F.one;
    for (int i = 0; i < n; i += 2) {
        int piv = -1;
        for (int j = i + 1; j < n; j++)
            if (isUnit(F, A[i][j])) {
                piv = j;
                break;
            }
        if (piv < 0) {  // no unit in row i: add row and column k to row and column i + 1 (Pf unchanged)
            uint64_t g = gcdModulus(F, A[i][i + 1]);
            for (int k = i + 2; k < n && g != 1; k++) {
                if (!A[i][k])
                    continue;
                const uint64_t gc = gcdModulus(F, F.add(A[i][i + 1], A[i][k]));
                if (gc < g) {
                    for (int r = 0; r < n; r++)
                        A[r][i + 1] = F.add(A[r][i + 1], A[r][k]);
                    for (int c = 0; c < n; c++)
                        A[i + 1][c] = F.add(A[i + 1][c], A[k][c]);
                    g = gc;
                }
            }
            if (g != 1)
                return 0;
            piv = i + 1;
        }
        if (piv != i + 1) {
            std::swap(A[i + 1], A[piv]);
            for (int r = 0; r < n; r++)
                std::swap(A[r][i + 1], A[r][piv]);
            ans = F.neg(ans);
        }
        const uint64_t v = A[i][i + 1];
        ans = F.mul(ans, v);
        const uint64_t iv = inverse(F, v);
        for (int a = i + 2; a < n; a++)
            for (int b = i + 2; b < n; b++) {
                const uint64_t t = F.sub(F.mul(A[i][a], A[i + 1][b]), F.mul(A[i + 1][a], A[i][b]));
                if (t)
                    A[a][b] = F.sub(A[a][b], F.mul(t, iv));
            }
    }
    return ans;
}

}  // namespace pplus7
