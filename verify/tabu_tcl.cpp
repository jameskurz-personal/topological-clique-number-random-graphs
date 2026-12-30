// Heuristic tabu search for the densest t-subgraph M_t(G(n,p)) paired with an
// exact Hopcroft-Karp bipartite matching test saturating the missing pairs of B.
// Reported M_t and T values are lower bounds on the true maxima.
// Compile: g++ -O3 -std=c++17 -fopenmp tabu_tcl.cpp -o tabu_tcl
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <numeric>
#include <queue>
#include <random>
#include <utility>
#include <vector>

using namespace std;
using Adj = vector<vector<uint8_t>>;

struct Result {
  int e;
  vector<int> B;
};

Result tabu(const Adj &A, int n, int t, long iters, mt19937_64 &g) {
  vector<uint8_t> in(n, 0);
  vector<int16_t> d(n, 0);
  vector<long> tb(n, 0);
  vector<int> perm(n);
  iota(perm.begin(), perm.end(), 0);
  shuffle(perm.begin(), perm.end(), g);
  for (int i = 0; i < t; i++) in[perm[i]] = 1;
  int e = 0;
  for (int v = 0; v < n; v++) {
    int s = 0;
    for (int u = 0; u < n; u++) s += in[u] & A[v][u];
    d[v] = s;
    if (in[v]) e += s;
  }
  e /= 2;
  Result best{-1, {}};
  long last = 0;
  for (long it = 1; it <= iters; it++) {
    int mi = 1 << 20, ma = -1;
    for (int v = 0; v < n; v++) {
      if (tb[v] > it) continue;
      if (in[v]) mi = min(mi, (int)d[v]);
      else ma = max(ma, (int)d[v]);
    }
    if (ma < 0 || mi > (1 << 19)) continue;
    static thread_local vector<int> out_cands, in_cands;
    out_cands.clear();
    in_cands.clear();
    for (int v = 0; v < n; v++) {
      if (tb[v] > it) continue;
      if (in[v]) {
        if (d[v] <= mi + 1) out_cands.push_back(v);
      } else if (d[v] >= ma - 1) {
        in_cands.push_back(v);
      }
    }
    int bg = -1000, bo = 0, bi = 0, ties = 0;
    for (int o : out_cands) {
      for (int i : in_cands) {
        int gn = d[i] - d[o] - A[i][o];
        if (gn > bg) {
          bg = gn; bo = o; bi = i; ties = 1;
        } else if (gn == bg && g() % (++ties) == 0) {
          bo = o; bi = i;
        }
      }
    }
    in[bo] = 0; in[bi] = 1; e += bg;
    const uint8_t *x = A[bi].data(), *y = A[bo].data();
    for (int v = 0; v < n; v++) d[v] += x[v] - y[v];
    tb[bo] = it + 5 + g() % 10;
    tb[bi] = it + 3 + g() % (t / 4 + 2);
    if (e > best.e) {
      best.e = e;
      best.B.clear();
      for (int v = 0; v < n; v++) if (in[v]) best.B.push_back(v);
      last = it;
    }
    if (it - last > iters / 4) {
      for (int k = 0; k < t / 5; k++) {
        int o, i;
        do o = g() % n; while (!in[o]);
        do i = g() % n; while (in[i]);
        e += d[i] - d[o] - A[i][o];
        in[o] = 0; in[i] = 1;
        for (int v = 0; v < n; v++) d[v] += A[i][v] - A[o][v];
      }
      last = it;
    }
  }
  return best;
}

int max_matching(const Adj &A, int n, const vector<int> &B, int &miss) {
  vector<uint8_t> in(n, 0);
  for (int v : B) in[v] = 1;
  vector<int> W;
  for (int v = 0; v < n; v++) if (!in[v]) W.push_back(v);
  vector<pair<int, int>> P;
  for (size_t i = 0; i < B.size(); i++)
    for (size_t j = 0; j < i; j++)
      if (!A[B[i]][B[j]]) P.push_back({B[i], B[j]});
  miss = (int)P.size();
  int L = (int)P.size(), Q = (int)W.size();
  vector<vector<int>> nbr(L);
  for (int l = 0; l < L; l++)
    for (int w = 0; w < Q; w++)
      if (A[P[l].first][W[w]] && A[P[l].second][W[w]]) nbr[l].push_back(w);
  vector<int> ml(L, -1), mr(Q, -1), dist(L);
  int res = 0;
  while (true) {
    queue<int> q;
    for (int l = 0; l < L; l++) {
      if (ml[l] < 0) { dist[l] = 0; q.push(l); }
      else dist[l] = -1;
    }
    bool found = false;
    while (!q.empty()) {
      int l = q.front(); q.pop();
      for (int w : nbr[l]) {
        int k = mr[w];
        if (k < 0) found = true;
        else if (dist[k] < 0) { dist[k] = dist[l] + 1; q.push(k); }
      }
    }
    if (!found) break;
    function<bool(int)> dfs = [&](int l) {
      for (int w : nbr[l]) {
        int k = mr[w];
        if (k < 0 || (dist[k] == dist[l] + 1 && dfs(k))) {
          ml[l] = w; mr[w] = l; return true;
        }
      }
      dist[l] = -1;
      return false;
    };
    for (int l = 0; l < L; l++) if (ml[l] < 0 && dfs(l)) res++;
  }
  return res;
}

int main(int argc, char **argv) {
  if (argc < 6) {
    fprintf(stderr, "Usage: %s n p samples iters seed [tref]\n", argv[0]);
    return 2;
  }
  int n = atoi(argv[1]);
  double p = atof(argv[2]);
  int S = atoi(argv[3]);
  long it = atol(argv[4]);
  int seed = atoi(argv[5]);
  double q = 1.0 - p;
  int tref = (int)lround(sqrt(2.0 * n / q) +
                         pow(p * p / (2.0 * q * q * q), 0.25) * pow(n, 0.25) * sqrt(log(n)) * 0.6);
  if (argc > 6) tref = atoi(argv[6]);
  #pragma omp parallel for schedule(dynamic, 1)
  for (int s = 0; s < S; s++) {
    mt19937_64 g(seed * 1000003ULL + s);
    Adj A(n, vector<uint8_t>(n, 0));
    bernoulli_distribution b(p);
    for (int i = 0; i < n; i++)
      for (int j = 0; j < i; j++) A[i][j] = A[j][i] = b(g);
    Result ref = tabu(A, n, tref, it, g);
    auto F = [&](const Result &r, int t) { return r.e - t * (t - 1) / 2 + n - t; };
    int t = tref;
    Result cur = ref, best;
    int T = -1;
    if (F(cur, t) >= 0) {
      while (F(cur, t) >= 0) { best = cur; T = t; t++; cur = tabu(A, n, t, it, g); }
    } else {
      while (F(cur, t) < 0) { t--; cur = tabu(A, n, t, it, g); }
      best = cur; T = t;
    }
    int miss = 0, ma = max_matching(A, n, best.B, miss);
    vector<uint8_t> in(n, 0);
    for (int x : best.B) in[x] = 1;
    int mi = 1 << 20, mo = 0;
    for (int x = 0; x < n; x++) {
      int d = 0;
      for (int y : best.B) d += A[x][y];
      if (in[x]) mi = min(mi, d);
      else mo = max(mo, d);
    }
    #pragma omp critical
    printf("%d %.2f %d %d %d %d %d %d %d %d\n", n, p, tref, ref.e, T, F(best, T), miss, ma, mi, mo),
        fflush(stdout);
  }
}
