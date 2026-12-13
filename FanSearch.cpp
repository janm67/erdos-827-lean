// Erdos 827, two-block grid. Build and run with
// g++ -O3 -std=c++17 FanSearch.cpp -o search && ./search
// This is an exploratory necessary test, not
// a Lean certificate. Digits 0,1,2 denote increasing radii and 3 a hole.
//
// Draw the perpendicular bisectors of the eight segments from apex a to
// the block sites. Each red/blue intersection is a circumcenter. There
// are no parallel pairs or concurrent triples of these lines by general position.
// At the middle and largest radii every line meets the closed disk
// (each has >=3 marked cells, at most two at the largest radius).
// A line tangent at the middle level can be treated by its coincident
// endpoints just after birth, as explained in match(). Same-side meetings
// at these two levels are forbidden by the two-block obstruction.
//
// Sweep a circle centered at a. A pair of chords has alternating endpoints
// iff their intersection lies inside. Their endpoints exchange circular
// order once, at the intersection. At one level the colored cells identify
// shared endpoints. Enumerate cyclic orders of these nodes. Expand them
// just after the middle level and just before the last. Between those
// levels only same-side pairs and possibly the hole can swap.
// A passing pattern need not be geometrically realizable.
#include <bits/stdc++.h>
using namespace std;
namespace enumeration {
using A = array<int, 16>;
using P = array<int, 4>;
vector<P> perms;
map<A, int> sol;
int ct[4], row[4][4], col[4][4];
A x;
void go(int i, int hi) {
  if (i == 16) {
    if (ct[0] < 5 || ct[1] < 5 || ct[2] < 5)
      return;
    A best = x;
    for (int tr = 0; tr < 2; tr++)
      for (auto p : perms)
        for (auto q : perms) {
          int f[] = {-1, -1, -1, 3}, n = 0;
          A y;
          bool worse = false, less = false;
          for (int k = 0; k < 16; k++) {
            int a = p[k / 4], b = q[k % 4], v = x[tr ? 4 * b + a : 4 * a + b];
            if (f[v] < 0)
              f[v] = n++;
            y[k] = f[v];
            if (!less && y[k] > best[k]) {
              worse = true;
              break;
            }
            less |= y[k] < best[k];
          }
          if (!worse)
            best = y;
        }
    sol[best] += 6;
    return;
  }
  for (int c = 0; c <= 3; c++) {
    if (c == 3 ? ct[3] > 0
               : c > hi + 1 || ct[c] >= 6 || row[i / 4][c] >= 2 ||
                     col[i % 4][c] >= 2)
      continue;
    x[i] = c;
    ct[c]++;
    row[i / 4][c]++;
    col[i % 4][c]++;
    go(i + 1, c == 3 ? hi : max(hi, c));
    ct[c]--;
    row[i / 4][c]--;
    col[i % 4][c]--;
  }
}
} // namespace enumeration
int a[8][2], cnt[8], c[8][8], pos[16], N;
int alt(int i, int j, int k, int l) {
  return ((pos[i] < pos[k]) ^ (pos[j] < pos[k])) ^
         ((pos[i] < pos[l]) ^ (pos[j] < pos[l]));
}
int checks[16][16][5], sz[16];
int seqs[16];
int level;
vector<int> nodes[16];
using Word = array<int, 16>;
struct State {
  Word word;
  unsigned crossed;
};
unordered_map<string, vector<State>> mp;
unsigned bit[8][8];
// One event per line pair at most. A pair whose chords already cross
// cannot cross again. A missing grid cell is allowed one extra event.
bool compatible(const State &from, const State &to) {
  if (from.crossed & ~to.crossed)
    return false;
  unsigned events = to.crossed ^ from.crossed;
  // At most 13 swaps on 16 circular positions, hence some fixed gap
  // between positions has no swap. Cut there to compare linear words.
  for (int i = 0; i < 16; i++) {
    for (int j = 0; j < 16; j++) {
      for (int dir : {1, -1}) {
        int positions[8][2], cnt[8] = {};
        for (int h = 0; h < 16; h++) {
          int x = to.word[(j + dir * h + 16) % 16];
          positions[x][cnt[x]++] = h;
        }
        int dest[16], count[8] = {};
        unsigned rem = events;
        bool good = true;
        for (int h = 0; h < 16 && good; h++) {
          int x = from.word[(i + h) % 16];
          dest[h] = positions[x][count[x]++];
          for (int k = h - 1; k >= 0; k--)
            if (dest[k] > dest[h]) {
              int y = from.word[(i + k) % 16];
              unsigned b = bit[x][y];
              if (!(rem & b)) {
                good = false;
                break;
              }
              rem ^= b;
            }
        }
        if (good && !rem)
          return true;
      }
    }
  }
  return false;
}

// Coarse lookup by circular runs of one side. Order within one run
// is discarded in this index only. compatible checks the full word.
string key(int *b) {
  vector<int> runs;
  int k = 0;
  while (k < 16 && b[k] / 4 == b[(k + 15) % 16] / 4)
    k++;
  for (int i = 0; i < 16; i++) {
    int u = b[(k + i) % 16];
    if (!i || u / 4 != b[(k + i + 15) % 16] / 4)
      runs.push_back(0);
    runs.back() += 1 << (u * 2);
  }
  string best;
  for (int d : {1, -1})
    for (int i = b[k] / 4; i < (int)runs.size(); i += 2) {
      string s;
      int n = runs.size();
      for (int j = 0; j < n; j++) {
        int t = runs[(i + d * j + n) % n];
        s += char(t);
        s += char(t >> 8);
      }
      if (best.empty() || s < best)
        best = s;
    }
  return best;
}
bool direct = false;
bool match() {
  // Shared endpoint splits so the two chords alternate after the
  // crossing and do not alternate before it. In the tangent case the
  // newborn chord brackets the other endpoint (three consecutive labels)
  // in the sense that the three local labels are newborn, other, newborn.
  // Represent this by placing the unused newborn endpoint next to the
  // shared node. At the largest level tangency is impossible: each line
  // already has an intersection at or below the middle level.
  int b[16], k = 0;
  for (int i = 0; i < N; i++) {
    int h = seqs[i];
    auto &u = nodes[h];
    int x = u[0];
    if (u.size() == 2) {
      int y = u[1];
      int e = a[x][0] ^ a[x][1] ^ h, f = a[y][0] ^ a[y][1] ^ h;
      if (((pos[e] - i - 1 + N) % N < (pos[f] - i - 1 + N) % N) != (level == 1))
        swap(x, y);
      b[k++] = x;
      b[k++] = y;
    } else
      b[k++] = x;
  }
  State state{};
  copy(b, b + 16, state.word.begin());
  for (int i = 0; i < 8; i++)
    for (int j = 0; j < i; j++)
      if (i / 4 == j / 4 || c[j][i] == 3) {
        if (alt(a[i][0], a[i][1], a[j][0], a[j][1]))
          state.crossed |= bit[i][j];
      }
  if (direct) {
    if (level == 1) {
      mp[""].push_back(state);
      return false;
    }
    for (auto &m : mp[""])
      if (compatible(m, state))
        return true;
    return false;
  }
  auto t = key(b);
  if (level == 1) {
    // Allow a hole swap across the boundary of adjacent runs.
    for (int i = 0; i < 16; i++)
      for (int j = 0; j < 16; j++)
        if (b[i] < 4 && b[j] >= 4 && c[b[i]][b[j]] == 3) {
          int x = b[i], y = b[j];
          if (alt(a[x][0], a[x][1], a[y][0], a[y][1]))
            continue;
          for (int d : {1, 15}) {
            int h = i;
            while (b[(h + d) % 16] < 4)
              h = (h + d) % 16;
            int k = (h + d) % 16;
            while (b[k] >= 4 && k != j)
              k = (k + d) % 16;
            if (k != j)
              continue;
            k = (h + d) % 16;
            swap(b[i], b[h]);
            swap(b[j], b[k]);
            swap(b[h], b[k]);
            mp[key(b)].push_back(state);
            swap(b[h], b[k]);
            swap(b[j], b[k]);
            swap(b[i], b[h]);
          }
        }
  }
  if (level == 1) {
    mp[t].push_back(state);
    return false;
  }
  auto it = mp.find(t);
  if (it != mp.end())
    for (auto &m : it->second)
      if (compatible(m, state))
        return true;
  return false;
}
bool rec(int i, int m) {
  if (!m)
    return match();
  for (int z = m; z; z &= z - 1) {
    int h = __builtin_ctz(z);
    pos[h] = i + 2;
    seqs[i + 1] = h;
    bool pass = true;
    for (int k = 0; k < sz[h]; k++) {
      auto b = checks[h][k];
      if (pos[b[0]] && pos[b[1]] && pos[b[2]] && pos[b[3]] &&
          alt(b[0], b[1], b[2], b[3]) != b[4]) {
        pass = false;
        break;
      }
    }
    if (pass && rec(i + 1, m ^ (1 << h)))
      return true;
    pos[h] = 0;
  }
  return false;
}
bool ok(string s, int v) {
  N = 0;
  memset(cnt, 0, sizeof cnt);
  memset(pos, 0, sizeof pos);
  memset(sz, 0, sizeof sz);
  for (int i = 0; i < 4; i++)
    for (int j = 4; j < 8; j++) {
      int k = c[i][j] = s[4 * i + j - 4] - 48;
      if (k == v) {
        a[i][cnt[i]++] = a[j][cnt[j]++] = N++;
      }
    }
  for (int i = 0; i < 8; i++) {
    if (!cnt[i]) {
      bool live = false;
      for (int j = 0; j < 4; j++)
        if ((i < 4 ? c[i][j + 4] : c[j][i]) < v)
          live = true;
      assert(live);
    }
    while (cnt[i] < 2)
      a[i][cnt[i]++] = N++;
  }
  for (int i = 0; i < 4; i++)
    for (int j = 4; j < 8; j++)
      if (cnt[i] && cnt[j] && c[i][j] != v && c[i][j] != 3) {
        int l[] = {a[i][0], a[i][1], a[j][0], a[j][1], c[i][j] < v};
        for (int h = 0; h < 4; h++)
          copy(l, l + 5, checks[l[h]][sz[l[h]]++]);
      }
  level = v;
  for (auto &u : nodes)
    u.clear();
  for (int i = 0; i < 8; i++)
    for (int j = 0; j < 2; j++)
      nodes[a[i][j]].push_back(i);
  seqs[0] = 0;
  pos[0] = 1;
  return rec(0, (1 << N) - 2);
}

bool passes(const string &s, bool exhaustive) {
  direct = exhaustive;
  mp.clear();
  ok(s, 1);
  return ok(s, 2);
}
string representative(string s) {
  string best = s;
  for (int tr = 0; tr < 2; tr++)
    for (auto p : enumeration::perms) {
      vector<string> rows;
      for (int i = 0; i < 4; i++) {
        string row;
        for (int j : p)
          row += s[tr ? 4 * j + i : 4 * i + j];
        rows.push_back(row);
      }
      sort(rows.begin(), rows.end());
      best = min(best, rows[0] + rows[1] + rows[2] + rows[3]);
    }
  return best;
}
int main() {
  int id = 0;
  for (int i = 0; i < 8; i++)
    for (int j = 0; j < i; j++)
      bit[i][j] = bit[j][i] = 1u << id++;
  enumeration::P order = {0, 1, 2, 3};
  do
    enumeration::perms.push_back(order);
  while (next_permutation(order.begin(), order.end()));
  enumeration::go(0, -1);
  cout << "Patterns ignoring color names " << enumeration::sol.size() << endl;
  map<string, bool> seen;
  int raw = 0;
  for (auto [matrix, multiplicity] : enumeration::sol) {
    raw += multiplicity;
    string ranks = "012";
    do {
      string s;
      for (int z : matrix)
        s += z == 3 ? '3' : ranks[z];
      auto canonical = representative(s);
      bool result = passes(s, false);
      if (seen.count(canonical) && seen.at(canonical) != result)
        throw logic_error("inconsistent orbit");
      seen[canonical] = result;
    } while (next_permutation(ranks.begin(), ranks.end()));
  }
  cout << "Labeled grids " << raw << " ordered classes " << seen.size() << endl;
  for (bool hole : {false, true}) {
    int total = 0, excluded = 0;
    for (auto [s, ok] : seen)
      if ((s.find('3') != string::npos) == hole) {
        total++;
        if (ok)
          continue;
        // Verify every rejection without the run index, on the canonical grid.
        if (passes(s, true))
          throw logic_error("direct check disagrees");
        excluded++;
        cout << "excluded " << s << endl;
      }
    cout << (hole ? "One hole" : "Full") << " total " << total << " excluded "
         << excluded << endl;
  }
}
