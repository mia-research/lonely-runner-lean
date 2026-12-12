/* Complete finite check, order eight, every 2-adic valuation <= KMAX + 2.
   Claim tested: every seven integer readings with every valuation <= KMAX+2 have a clear odd
   numerator u / 2^(j+3), some j in {0, ..., KMAX+3}: u K mod 2^(j+3) in [2^j, 7*2^j].
   Reductions as in scale_cover_k1_complete_v1.py: residues mod 2^(KMAX+6); each reading up to sign;
   one odd reading normalised to 1 (all-even vectors handled by the KMAX-1 case, scale shift by one).
   Usage: ./scale_cover_complete_v1 KMAX [NS STOP]   (KMAX = 1 reproduces the Python check)
   Control: NS < KMAX+4 drops the top scales; STOP > 0 ends after STOP covered tuples.
   Exact integer arithmetic; masks as unsigned __int128 per scale (needs 4*2^j <= 128, j <= 5). */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static int KMAX, NS, MOD, NC; static int cls[256];
static u128 msk[256][8], full[8]; static int maxb[8];
static long long nodes = 0, found = 0, stop = 0; static int chosen[7];
static int pc(u128 x){ return __builtin_popcountll((unsigned long long)x) + __builtin_popcountll((unsigned long long)(x>>64)); }
static int nu2(int x){ int s=0; while(x%2==0){x/=2;s++;} return s; }
static void dfs(int start, int depth, u128 *cov){
  nodes++;
  int rem = 7 - depth;
  for(int j=0;j<NS;j++) if(pc(full[j] & ~cov[j]) > rem*maxb[j]) return;
  if(rem==0){ found++; if(stop>0 && found>=stop){ printf("  stopped after %lld covered\n", found); exit(0);} if(found<=20){ printf("  covered:"); for(int i=0;i<7;i++) printf(" %d",chosen[i]); printf("\n"); } return; }
  u128 nc[8];
  for(int idx=start; idx<NC; idx++){
    int r = cls[idx]; chosen[depth]=r;
    for(int j=0;j<NS;j++) nc[j]=cov[j]|msk[idx][j];
    dfs(idx, depth+1, nc);
  }
}
int main(int argc, char **argv){
  KMAX = argc>1 ? atoi(argv[1]) : 1;
  NS = argc>2 ? atoi(argv[2]) : KMAX + 4; MOD = 1 << (KMAX + 6);
  stop = argc>3 ? atoll(argv[3]) : 0;
  NC = 0;
  for(int r=1;r<=MOD/2;r++) if(nu2(r) <= KMAX+2) cls[NC++] = r;
  for(int j=0;j<NS;j++){
    int M = 1<<(j+3), D = 1<<j, nu = M/2;
    full[j] = (nu==128) ? ~(u128)0 : (((u128)1)<<nu) - 1;
    maxb[j]=0;
    for(int c=0;c<NC;c++){
      u128 m=0; int i=0;
      for(int u=1;u<M;u+=2,i++){ long long x = ((long long)u*cls[c]) % M; if(!(D<=x && x<=7*D)) m |= ((u128)1)<<i; }
      msk[c][j]=m; if(pc(m)>maxb[j]) maxb[j]=pc(m);
    }
  }
  printf("KMAX %d: classes %d, scales 0..%d, modulus %d\n", KMAX, NC, NS-1, MOD); fflush(stdout);
  int one = -1; for(int c=0;c<NC;c++) if(cls[c]==1) one=c;
  u128 cov[8]; for(int j=0;j<NS;j++) cov[j]=msk[one][j];
  chosen[0]=1;
  dfs(0,1,cov);
  printf("nodes %lld; seven-tuples covered at every scale: %lld\n", nodes, found);
  return 0;
}
