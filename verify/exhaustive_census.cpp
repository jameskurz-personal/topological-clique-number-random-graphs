// Exhaustive verification of Lemmas 2.2, 2.3, Hall routing, and p-biased cube
// influence identities across all 33,866 labelled simple graphs on n = 2..6 vertices.
// Compile: g++ -O3 -std=c++17 exhaustive_census.cpp -o exhaustive_census
#include <array>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <vector>

using namespace std;
using ld = long double;

int main() {
  long long graphs = 0, steps = 0, del = 0, fail = 0, ok = 0, pc = 0;
  ld maxerr = 0, mx = 0;
  for (int n = 2; n <= 6; n++) {
    int N = n * (n - 1) / 2, z = 1 << n;
    int mask[64] = {}, size[64];
    for (int b = 0; b < z; b++) {
      size[b] = __builtin_popcount(b);
      for (int i = 0, e = 0; i < n; i++)
        for (int j = 0; j < i; j++, e++)
          if ((b >> i & 1) && (b >> j & 1)) mask[b] |= 1 << e;
    }
    vector<array<int, 7>> M(1 << N);
    for (int g = 0; g < (1 << N); g++) {
      graphs++;
      int win[7] = {}, val[64];
      auto &best = M[g];
      best.fill(-1);
      for (int b = 1; b < z; b++) {
        val[b] = __builtin_popcount(mask[b] & g);
        int t = size[b];
        if (val[b] > best[t]) best[t] = val[b], win[t] = b;
      }
      int T = 0;
      for (int t = 1; t <= n; t++) {
        if (best[t] + n >= t * (t + 1) / 2) T = t;
        if (t < n) {
          steps++;
          assert((best[t + 1] - best[t]) * (t + 1) <= 2 * best[t + 1] &&
                 best[t + 1] - best[t] <= t);
        }
        for (int w = 0; w < z; w++)
          if (!(w & win[t])) {
            int j = 0;
            for (int b = 1; b < z; b++)
              if (size[b] == t && !(b & w) && (!j || val[b] > val[j])) j = b;
            del++;
            assert(j == win[t]);
          }
      }
      int B = win[T];
      vector<int> rows;
      for (int a = 1; a < z; a++)
        if ((B & a) == a && size[a] == 2 && !(g & mask[a])) {
          int row = 0;
          for (int w = 1; w < z; w *= 2)
            if (!(w & B) && __builtin_popcount(g & mask[a | w]) == 2) row |= w;
          rows.push_back(row);
        }
      bool hall = true;
      for (int s = 1; s < (1 << rows.size()); s++) {
        int u = 0;
        for (int i = 0; i < (int)rows.size(); i++)
          if (s >> i & 1) u |= rows[i];
        hall &= size[u] >= __builtin_popcount(s);
      }
      if (hall) ok++;
      else fail++;
    }
    for (ld p : {0.001L, 0.03L, 0.1L, 0.3L, 0.5L, 0.8L, 0.99L})
      for (int t = 2; t <= n; t++) {
        ld q = 1 - p, mu = 0, v = 0, rhs = 0, tot = 0;
        ld d[16] = {}, l1[16] = {}, l2[16] = {}, in[16] = {};
        for (int g = 0; g < (1 << N); g++) {
          int a = __builtin_popcount(g);
          ld wt = powl(p, a) * powl(q, N - a);
          mu += wt * M[g][t];
          for (int e = 0; e < N; e++) {
            int x = g >> e & 1, h = M[g | (1 << e)][t] - M[g & ~(1 << e)][t];
            assert(h == 0 || h == 1);
            ld y = M[g][t] - (p * M[g | (1 << e)][t] + q * M[g & ~(1 << e)][t]);
            d[e] += wt * h;
            in[e] += wt * x * h;
            l1[e] += wt * fabsl(y);
            l2[e] += wt * y * y;
          }
        }
        for (int g = 0; g < (1 << N); g++) {
          int a = __builtin_popcount(g);
          v += powl(p, a) * powl(q, N - a) * powl(M[g][t] - mu, 2);
        }
        for (int e = 0; e < N; e++) {
          maxerr = max({maxerr, fabsl(d[e] - d[0]), fabsl(in[e] - p * d[e]),
                        fabsl(l1[e] - 2 * p * q * d[e]), fabsl(l2[e] - p * q * d[e])});
          rhs += logl(2 / (p * q)) * l2[e] / (1 + logl(sqrtl(l2[e]) / l1[e]));
          tot += in[e];
        }
        assert(tot <= mu + 1e-12);
        pc++;
        mx = max(mx, v / rhs);
      }
  }
  cout << setprecision(14) << "graphs " << graphs << " steps " << steps
       << " deletions " << del << " Hall wins/fails " << ok << " " << fail
       << " cube cases " << pc << " max residual " << maxerr
       << " largest ratio " << mx << endl;
}
