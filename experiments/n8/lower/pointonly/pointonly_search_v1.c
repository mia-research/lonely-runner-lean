/* Exhaustive search (E1060): primitive multisets of seven positive integer readings in 1..N whose lonely set in (0,1]
   (every reading at circular distance >= 1/8) contains no interval of positive width. Exact integer arithmetic:
   blocks are open intervals ((8j-1)/(8K), (8j+1)/(8K)); by the symmetry t -> 1-t it suffices to sweep (0,1/2].
   Prints each hit with its lonely points in (0,1/2]. Usage: ./pointonly_search_v1 N */
#include <stdio.h>
#include <stdlib.h>
typedef struct { long a, b, c; } I;   /* left (a/c), right (b/c), c = 8K */
static int cmpI(const void *x, const void *y) {
  const I *p = x, *q = y; long l = p->a * q->c, r = q->a * p->c;
  return (l > r) - (l < r);
}
static long gcd(long a, long b) { while (b) { long t = a % b; a = b; b = t; } return a; }
static I iv[4096]; static long pa[256], pc[256];
/* returns number of lonely points in (0,1/2] if point-only, else -1 */
static int pointonly(const int *K) {
  int n = 0;
  for (int i = 0; i < 7; i++) {
    long k = K[i], c = 8 * k;
    for (long j = 0; 8 * j - 1 < 4 * k + 1; j++) {  /* left end < 1/2 + something */
      iv[n].a = 8 * j - 1; iv[n].b = 8 * j + 1; iv[n].c = c; n++;
    }
  }
  qsort(iv, n, sizeof(I), cmpI);
  long Ra = 0, Rc = 1; int np = 0;          /* covered up to Ra/Rc (open blocks) */
  for (int i = 0; i < n; i++) {
    long l = iv[i].a * Rc, r = Ra * iv[i].c;  /* compare left end with R */
    if (2 * Ra >= Rc) break;                  /* reached 1/2 */
    if (l > r) {                              /* gap (R, left): positive width, unless left >= 1/2 and R = 1/2 */
      return -1;
    }
    if (l == r && Ra > 0) { pa[np] = Ra; pc[np] = Rc; np++; }
    if (iv[i].b * Rc > Ra * iv[i].c) { Ra = iv[i].b; Rc = iv[i].c; }
  }
  if (2 * Ra < Rc) return -1;                 /* gap up to 1/2 */
  if (2 * Ra == Rc) { pa[np] = 1; pc[np] = 2; np++; } /* 1/2 itself: point (symmetric) */
  return np;
}
int main(int argc, char **argv) {
  int N = argc > 1 ? atoi(argv[1]) : 24, K[7]; long tested = 0, hits = 0;
  for (K[0] = 1; K[0] <= N; K[0]++) for (K[1] = K[0]; K[1] <= N; K[1]++) for (K[2] = K[1]; K[2] <= N; K[2]++)
  for (K[3] = K[2]; K[3] <= N; K[3]++) for (K[4] = K[3]; K[4] <= N; K[4]++) for (K[5] = K[4]; K[5] <= N; K[5]++)
  for (K[6] = K[5]; K[6] <= N; K[6]++) {
    long g = K[0]; for (int i = 1; i < 7; i++) g = gcd(g, K[i]); if (g != 1) continue;
    tested++;
    int np = pointonly(K);
    if (np >= 0) {
      hits++; printf("HIT (%d,%d,%d,%d,%d,%d,%d) points:", K[0],K[1],K[2],K[3],K[4],K[5],K[6]);
      for (int p = 0; p < np; p++) { long g2 = gcd(pa[p], pc[p]); printf(" %ld/%ld", pa[p]/g2, pc[p]/g2); }
      printf("\n");
    }
  }
  printf("N=%d primitive multisets %ld, point-only (incl. empty lonely set) %ld\n", N, tested, hits);
  return 0;
}
