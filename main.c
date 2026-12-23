#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <ctype.h>
#include <math.h>
#include <time.h>
#if defined(__GNUC__) && defined(__x86_64__)
  #include <immintrin.h>
  #define HAVE_X86_SIMD 1
#else
  #define HAVE_X86_SIMD 0
#endif
#ifdef _WIN32
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0600
#endif
  #include <windows.h>
  #include <conio.h>
#else
  #include <sys/time.h>
  #include <sys/select.h>
  #include <unistd.h>
#endif

#ifdef CE_EMBEDDED
extern const unsigned char ce_sf_start[],ce_sf_end[];
extern const unsigned char ce_fd_start[],ce_fd_end[];
extern const unsigned char ce_book_start[],ce_book_end[];
static size_t blob_size(const unsigned char *start,const unsigned char *end){
  return (size_t)((uintptr_t)end-(uintptr_t)start);
}
#endif

typedef uint64_t U64; typedef int Move;
#define MAX_PLY 96
#define INF 32000
#define MATE 30000
#define MATE_BND (MATE-MAX_PLY)
#define NO_EP 64
#define EMPTY 12
#define REP_MAX 16384
#define REP_KEEP (REP_MAX-1024)
#define HMAX 16384
enum {WHITE,BLACK};
enum {PAWN,KNIGHT,BISHOP,ROOK,QUEEN,KING};
enum {F_QUIET,F_DPUSH,F_KCASTLE,F_QCASTLE,F_CAPT,F_EP,F_PROMO,F_PROMO_CAPT};
enum {GEN_ALL,GEN_CAPT};
enum {TT_EXACT,TT_LOWER,TT_UPPER};
#define MOVE(f,t,p,fl) ((f)|((t)<<6)|((p)<<12)|((fl)<<16))
#define FROM(m) ((m)&63)
#define TO(m) (((m)>>6)&63)
#define PROMO(m) (((m)>>12)&7)
#define FLAG(m) (((m)>>16)&15)
#define M16(m) ((m)&0x7FFF)
#define FILE_OF(s) ((s)&7)
#define RANK_OF(s) ((s)>>3)
#define FILE_A 0x0101010101010101ULL
#define FILE_H 0x8080808080808080ULL
#define ABS(x) ((x)<0?-(x):(x))
#define MAX(a,b) ((a)>(b)?(a):(b))
#define MIN(a,b) ((a)<(b)?(a):(b))

static inline int lsb(U64 b){ return __builtin_ctzll(b); }
static inline int msb(U64 b){ return 63^__builtin_clzll(b); }
static inline int pcnt(U64 b){ return __builtin_popcountll(b); }
static inline int pop_lsb(U64*b){ int s=lsb(*b); *b&=*b-1; return s; }

static U64 pawn_att[2][64],knight_att[64],king_att[64],rays[8][64],kzone[64];
static const int d_df[8]={0,1,1,1,0,-1,-1,-1},d_dr[8]={1,1,0,-1,-1,-1,0,1},d_pos[8]={1,1,1,0,0,0,0,1};
static U64 file_mask[8],adj_files[64],passed_span[2][64],front_span[2][64],shield[2][64],rank_mask[8];
static int castle_mask[64],kdist[64][64],sqcolor[64];
static int lmr_red[MAX_PLY][256],lmp_thr[16][2];
static U64 z_piece[12][64],z_side,z_castle[16],z_ep[65];
static U64 rng=0x9E3779B97F4A7C15ULL;
static U64 rnd64(void){ U64 z=(rng+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;
  z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }

static inline U64 ray_att(int sq,U64 occ,int d){ U64 r=rays[d][sq],b=r&occ;
  if(b) r&=~rays[d][d_pos[d]?lsb(b):msb(b)]; return r; }
static inline U64 bishop_attacks(int s,U64 o){ return ray_att(s,o,1)|ray_att(s,o,3)|ray_att(s,o,5)|ray_att(s,o,7); }
static inline U64 rook_attacks(int s,U64 o){ return ray_att(s,o,0)|ray_att(s,o,2)|ray_att(s,o,4)|ray_att(s,o,6); }
static inline U64 queen_attacks(int s,U64 o){ return bishop_attacks(s,o)|rook_attacks(s,o); }

static const int VAL[6]={100,320,330,500,950,20000};

static void init_tables(void){
  for(int s=0;s<64;s++){
    int f=FILE_OF(s),r=RANK_OF(s); sqcolor[s]=(f+r)&1;
    pawn_att[0][s]=pawn_att[1][s]=0;
    if(r<7){ if(f>0) pawn_att[0][s]|=1ULL<<(s+7); if(f<7) pawn_att[0][s]|=1ULL<<(s+9); }
    if(r>0){ if(f>0) pawn_att[1][s]|=1ULL<<(s-9); if(f<7) pawn_att[1][s]|=1ULL<<(s-7); }
    knight_att[s]=king_att[s]=0;
    const int kn[8]={17,15,10,6,-6,-10,-15,-17},kg[8]={8,9,1,-7,-8,-9,-1,7};
    for(int i=0;i<8;i++){
      int t=s+kn[i];
      if(t>=0&&t<64){ int dd=ABS(FILE_OF(t)-f),dr=ABS(RANK_OF(t)-r); if(dd<=2&&dr<=2&&dd+dr==3) knight_att[s]|=1ULL<<t; }
      int t2=s+kg[i];
      if(t2>=0&&t2<64&&ABS(FILE_OF(t2)-f)<=1&&ABS(RANK_OF(t2)-r)<=1) king_att[s]|=1ULL<<t2;
    }
    kzone[s]=king_att[s]|(1ULL<<s);
    for(int d=0;d<8;d++){ U64 b=0; int cf=f,cr=r;
      for(;;){ cf+=d_df[d]; cr+=d_dr[d]; if(cf<0||cf>7||cr<0||cr>7) break; b|=1ULL<<(cr*8+cf); }
      rays[d][s]=b; }
    for(int t=0;t<64;t++) kdist[s][t]=MAX(ABS(FILE_OF(s)-FILE_OF(t)),ABS(RANK_OF(s)-RANK_OF(t)));
  }
  for(int f=0;f<8;f++){ file_mask[f]=0; for(int r=0;r<8;r++) file_mask[f]|=1ULL<<(r*8+f); }
  for(int r=0;r<8;r++){ rank_mask[r]=0; for(int f=0;f<8;f++) rank_mask[r]|=1ULL<<(r*8+f); }
  for(int s=0;s<64;s++){
    int f=FILE_OF(s),r=RANK_OF(s);
    adj_files[s]=(f>0?file_mask[f-1]:0)|(f<7?file_mask[f+1]:0);
    for(int c=0;c<2;c++){ U64 ps=0,fs=0,sh=0;
      for(int rr=0;rr<8;rr++){ int ahead=c==WHITE?rr>r:rr<r; if(!ahead) continue;
        int dist=c==WHITE?rr-r:r-rr;
        for(int ff=(f>0?f-1:0);ff<=(f<7?f+1:7);ff++){ U64 b=1ULL<<(rr*8+ff); ps|=b; if(ff==f) fs|=b; if(dist<=2) sh|=b; } }
      passed_span[c][s]=ps; front_span[c][s]=fs; shield[c][s]=sh; }
  }
  for(int i=0;i<64;i++) castle_mask[i]=15;
  castle_mask[4]=12; castle_mask[7]=14; castle_mask[0]=13;
  castle_mask[60]=3; castle_mask[63]=11; castle_mask[56]=7;
  for(int p=0;p<12;p++) for(int s=0;s<64;s++) z_piece[p][s]=rnd64();
  z_side=rnd64(); for(int i=0;i<16;i++) z_castle[i]=rnd64(); for(int i=0;i<65;i++) z_ep[i]=rnd64();
  for(int d=0;d<MAX_PLY;d++) for(int m=0;m<256;m++)
    lmr_red[d][m]=(d<1||m<1)?0:(int)(0.75+log((double)(d<1?1:d))*log((double)(m<1?1:m))/2.25);
  for(int d=0;d<16;d++){ lmp_thr[d][1]=3+d*d; lmp_thr[d][0]=2+d*d/2; }
}

#define ACC_STACK 128

typedef struct { int16_t v[2][128]; uint8_t computed,nadd,nsub,pad; uint8_t add_pc[2],add_sq[2],sub_pc[2],sub_sq[2]; } AccEntry;
typedef struct { U64 pieces[2][6],occ[2],all; int board[64]; int side,castle,ep,half,full; U64 key;
                 int ai,track; AccEntry accs[ACC_STACK]; } Pos;
typedef struct { Move move; int captured,castle,ep,half,full; U64 key; } Undo;
typedef struct { Move moves[256]; int count; } MoveList;

static int sf_loaded,opt_sf=1;
static int16_t sf_w[768][128] __attribute__((aligned(64))),sf_b[128] __attribute__((aligned(64))),sf_o[256] __attribute__((aligned(64)));
static float sf_bias;
static int sf_acc_ok,sf_out_ok;
static int cmp_int(const void*a,const void*b){ int x=*(const int*)a,y=*(const int*)b; return (x>y)-(x<y); }
static void sf_check_ranges(void){

  int ok=1;
  for(int j=0;j<128&&ok;j++){
    int v[768]; for(int f=0;f<768;f++) v[f]=sf_w[f][j];
    qsort(v,768,sizeof(int),cmp_int);
    long hi=sf_b[j],lo=sf_b[j];
    for(int i=0;i<32;i++){ if(v[767-i]>0) hi+=v[767-i]; if(v[i]<0) lo+=v[i]; }
    if(hi>32767||lo<-32768) ok=0; }
  sf_acc_ok=ok;

  long mx=0; for(int i=0;i<256;i++){ long a=sf_o[i]<0?-(long)sf_o[i]:sf_o[i]; if(a>mx) mx=a; }
  sf_out_ok=(mx*65025L*16L<=2147483647L);
}

static int read_weights(const char *path,void **parts,const size_t *sizes,int n){
 FILE*f=fopen(path,"rb"); if(!f)return 0; int ok=1;
 for(int i=0;i<n;i++)if(fread(parts[i],1,sizes[i],f)!=sizes[i]){ok=0;break;}
 if(ok&&fgetc(f)!=EOF)ok=0;
 fclose(f); return ok?1:-1;
}
#ifdef CE_EMBEDDED
static int read_blob(const unsigned char *blob,size_t len,void **parts,const size_t *sizes,int n){
  size_t need=0;
  for(int i=0;i<n;i++) need+=sizes[i];
  if(len!=need) return -1;
  for(int i=0;i<n;i++){ memcpy(parts[i],blob,sizes[i]); blob+=sizes[i]; }
  return 1;
}
#endif
static char exe_dir[1024]="",sf_path[1200]="",sf_status[1400]="";
static void find_exe_dir(const char *argv0){
#ifdef _WIN32
  (void)argv0;
  DWORD n=GetModuleFileNameA(NULL,exe_dir,(DWORD)sizeof exe_dir);
  if(n==0||n>=sizeof exe_dir){ exe_dir[0]=0; return; }
#else
  ssize_t n=readlink("/proc/self/exe",exe_dir,sizeof exe_dir-1);
  if(n>0) exe_dir[n]=0;
  else if(argv0&&strlen(argv0)<sizeof exe_dir) strcpy(exe_dir,argv0);
  else { exe_dir[0]=0; return; }
#endif
  char *sl=strrchr(exe_dir,'/');
#ifdef _WIN32
  char *bs=strrchr(exe_dir,'\\'); if(bs&&(!sl||bs>sl)) sl=bs;
#endif
  if(sl) sl[1]=0; else exe_dir[0]=0;
}
#define LOAD(path,...) read_weights(path,(void*[]){__VA_ARGS__},sizes,sizeof sizes/sizeof sizes[0])
static void neural_init(void){
 size_t sizes[]={sizeof sf_w,sizeof sf_b,sizeof sf_o,sizeof sf_bias};
 static const char *names[]={"weights/solar_flare.bin","solar_flare.bin"};
 char path[1200]; int bad=0;
 for(int pass=0;pass<2&&!sf_loaded;pass++){
   if(pass==0&&!exe_dir[0]) continue;
   for(int k=0;k<2&&!sf_loaded;k++){
     snprintf(path,sizeof path,"%s%s",pass==0?exe_dir:"",names[k]);
     int r=LOAD(path,sf_w,sf_b,sf_o,&sf_bias);
     if(r==1){ sf_loaded=1; snprintf(sf_path,sizeof sf_path,"%s",path); }
     else if(r<0){ bad=1; snprintf(sf_path,sizeof sf_path,"%s",path); } } }
#ifdef CE_EMBEDDED
 if(!sf_loaded){
   int r=read_blob(ce_sf_start,blob_size(ce_sf_start,ce_sf_end),
     (void*[]){sf_w,sf_b,sf_o,&sf_bias},sizes,sizeof sizes/sizeof sizes[0]);
   if(r==1){ sf_loaded=1; snprintf(sf_path,sizeof sf_path,"embedded solar_flare.bin"); }
   else { bad=1; snprintf(sf_path,sizeof sf_path,"embedded solar_flare.bin"); }
 }
#endif
 if(sf_loaded) sf_check_ranges();
 if(sf_loaded) snprintf(sf_status,sizeof sf_status,"info string Solar Flare loaded from %s%s",sf_path,
     sf_acc_ok?"":" (weights too large for int16 accumulators: exact slow path, SIMD disabled)");
 else if(bad)  snprintf(sf_status,sizeof sf_status,"info string Solar Flare: %s has wrong size (expected %zu bytes), using classical eval",sf_path,sizes[0]+sizes[1]+sizes[2]+sizes[3]);
 else          snprintf(sf_status,sizeof sf_status,"info string Solar Flare: weights/solar_flare.bin not found (looked next to the executable and in the working directory), using classical eval");
 fprintf(stderr,"Neural weights: SF=%d\n",sf_loaded);
}

enum { SIMD_SCALAR=0, SIMD_AVX2=1, SIMD_AVX512=2 };
static int simd_level=SIMD_SCALAR,simd_max=SIMD_SCALAR,simd_auto=SIMD_SCALAR;
typedef void (*upd_fn)(int16_t*,const int16_t*,const int16_t*,const int16_t*,const int16_t*,const int16_t*);
typedef int64_t (*out_fn)(const int16_t*,const int16_t*);
static upd_fn acc_upd; static out_fn acc_out;
static const char *simd_name[]={"scalar","avx2","avx512"};

static void upd_scalar(int16_t*d,const int16_t*s,const int16_t*a0,const int16_t*a1,const int16_t*s0,const int16_t*s1){
  for(int j=0;j<128;j++){ int v=s[j]+a0[j]-s0[j]; if(a1) v+=a1[j]; if(s1) v-=s1[j]; d[j]=(int16_t)v; } }

static int64_t out_scalar(const int16_t*a,const int16_t*b){
  int64_t sum=0;
  for(int c=0;c<2;c++){ const int16_t*x=c?b:a; for(int j=0;j<128;j++){ int v=x[j]; v=v<0?0:(v>255?255:v); sum+=(int64_t)v*v*sf_o[c*128+j]; } }
  return sum; }

#if HAVE_X86_SIMD
__attribute__((target("avx2")))
static void upd_avx2(int16_t*d,const int16_t*s,const int16_t*a0,const int16_t*a1,const int16_t*s0,const int16_t*s1){
  for(int i=0;i<128;i+=16){
    __m256i v=_mm256_loadu_si256((const __m256i*)(s+i));
    v=_mm256_add_epi16(v,_mm256_loadu_si256((const __m256i*)(a0+i)));
    v=_mm256_sub_epi16(v,_mm256_loadu_si256((const __m256i*)(s0+i)));
    if(a1) v=_mm256_add_epi16(v,_mm256_loadu_si256((const __m256i*)(a1+i)));
    if(s1) v=_mm256_sub_epi16(v,_mm256_loadu_si256((const __m256i*)(s1+i)));
    _mm256_storeu_si256((__m256i*)(d+i),v); } }

__attribute__((target("avx2")))
static int64_t out_avx2(const int16_t*a,const int16_t*b){
  const __m256i zero=_mm256_setzero_si256(),c255=_mm256_set1_epi16(255);
  __m256i lo_acc=zero,hi_acc=zero;
  for(int h=0;h<2;h++){
    const int16_t*x=h?b:a; const int16_t*w=sf_o+h*128;
    for(int i=0;i<128;i+=16){
      __m256i v=_mm256_loadu_si256((const __m256i*)(x+i));
      v=_mm256_min_epi16(_mm256_max_epi16(v,zero),c255);
      __m256i t=_mm256_mullo_epi16(v,v);
      __m256i wv=_mm256_loadu_si256((const __m256i*)(w+i));
      __m256i lo=_mm256_mullo_epi16(t,wv);
      __m256i hi=_mm256_mulhi_epi16(t,wv);
      hi=_mm256_add_epi16(hi,_mm256_and_si256(wv,_mm256_srai_epi16(t,15)));
      lo_acc=_mm256_add_epi32(lo_acc,_mm256_unpacklo_epi16(lo,hi));
      hi_acc=_mm256_add_epi32(hi_acc,_mm256_unpackhi_epi16(lo,hi)); } }

  __m256i s64=_mm256_add_epi64(_mm256_add_epi64(_mm256_cvtepi32_epi64(_mm256_castsi256_si128(lo_acc)),_mm256_cvtepi32_epi64(_mm256_extracti128_si256(lo_acc,1))),
                               _mm256_add_epi64(_mm256_cvtepi32_epi64(_mm256_castsi256_si128(hi_acc)),_mm256_cvtepi32_epi64(_mm256_extracti128_si256(hi_acc,1))));
  __m128i h=_mm_add_epi64(_mm256_castsi256_si128(s64),_mm256_extracti128_si256(s64,1));
  return (int64_t)_mm_cvtsi128_si64(h)+(int64_t)_mm_extract_epi64(h,1); }

__attribute__((target("avx512f,avx512bw")))
static void upd_avx512(int16_t*d,const int16_t*s,const int16_t*a0,const int16_t*a1,const int16_t*s0,const int16_t*s1){
  for(int i=0;i<128;i+=32){
    __m512i v=_mm512_loadu_si512((const void*)(s+i));
    v=_mm512_add_epi16(v,_mm512_loadu_si512((const void*)(a0+i)));
    v=_mm512_sub_epi16(v,_mm512_loadu_si512((const void*)(s0+i)));
    if(a1) v=_mm512_add_epi16(v,_mm512_loadu_si512((const void*)(a1+i)));
    if(s1) v=_mm512_sub_epi16(v,_mm512_loadu_si512((const void*)(s1+i)));
    _mm512_storeu_si512((void*)(d+i),v); } }
__attribute__((target("avx512f,avx512bw")))
static int64_t out_avx512(const int16_t*a,const int16_t*b){
  const __m512i zero=_mm512_setzero_si512(),c255=_mm512_set1_epi16(255);
  __m512i lo_acc=zero,hi_acc=zero;
  for(int h=0;h<2;h++){
    const int16_t*x=h?b:a; const int16_t*w=sf_o+h*128;
    for(int i=0;i<128;i+=32){
      __m512i v=_mm512_loadu_si512((const void*)(x+i));
      v=_mm512_min_epi16(_mm512_max_epi16(v,zero),c255);
      __m512i t=_mm512_mullo_epi16(v,v);
      __m512i wv=_mm512_loadu_si512((const void*)(w+i));
      __m512i lo=_mm512_mullo_epi16(t,wv);
      __m512i hi=_mm512_mulhi_epi16(t,wv);
      hi=_mm512_add_epi16(hi,_mm512_and_si512(wv,_mm512_srai_epi16(t,15)));
      lo_acc=_mm512_add_epi32(lo_acc,_mm512_unpacklo_epi16(lo,hi));
      hi_acc=_mm512_add_epi32(hi_acc,_mm512_unpackhi_epi16(lo,hi)); } }
  __m512i s64=_mm512_add_epi64(
      _mm512_add_epi64(_mm512_cvtepi32_epi64(_mm512_castsi512_si256(lo_acc)),_mm512_cvtepi32_epi64(_mm512_extracti64x4_epi64(lo_acc,1))),
      _mm512_add_epi64(_mm512_cvtepi32_epi64(_mm512_castsi512_si256(hi_acc)),_mm512_cvtepi32_epi64(_mm512_extracti64x4_epi64(hi_acc,1))));
  return (int64_t)_mm512_reduce_add_epi64(s64); }
#endif

static void simd_set(int level){
  if(level>simd_max) level=simd_max; if(level<0) level=0;
  simd_level=level;
  acc_upd=upd_scalar; acc_out=out_scalar;
#if HAVE_X86_SIMD
  if(level==SIMD_AVX2){ acc_upd=upd_avx2; if(sf_out_ok) acc_out=out_avx2; }
  else if(level==SIMD_AVX512){ acc_upd=upd_avx512; if(sf_out_ok) acc_out=out_avx512; }
#endif
}
static void simd_detect(void){
  simd_max=SIMD_SCALAR;
#if HAVE_X86_SIMD
  __builtin_cpu_init();
  if(__builtin_cpu_supports("avx2")) simd_max=SIMD_AVX2;
  if(__builtin_cpu_supports("avx512f")&&__builtin_cpu_supports("avx512bw")) simd_max=SIMD_AVX512;
#endif
  simd_auto=simd_max>SIMD_AVX2?SIMD_AVX2:simd_max;
  simd_set(simd_auto);
}

static inline const int16_t *sf_row(int g,int pc,int sq){ return g==0 ? sf_w[pc*64+sq] : sf_w[((pc+6)%12)*64+(sq^56)]; }

static inline void acc_push(Pos*p){
  if(p->ai+1>=ACC_STACK){ fprintf(stderr,"accumulator stack overflow\n"); abort(); }
  AccEntry*e=&p->accs[++p->ai]; e->computed=0; e->nadd=0; e->nsub=0; }
static inline void acc_rec_add(Pos*p,int pc,int sq){ AccEntry*e=&p->accs[p->ai];
  if(e->nadd<2){ e->add_pc[e->nadd]=(uint8_t)pc; e->add_sq[e->nadd]=(uint8_t)sq; e->nadd++; } }
static inline void acc_rec_sub(Pos*p,int pc,int sq){ AccEntry*e=&p->accs[p->ai];
  if(e->nsub<2){ e->sub_pc[e->nsub]=(uint8_t)pc; e->sub_sq[e->nsub]=(uint8_t)sq; e->nsub++; } }

static void acc_apply(AccEntry*c,const AccEntry*par){
  for(int g=0;g<2;g++){
    const int16_t *a0=sf_row(g,c->add_pc[0],c->add_sq[0]),*a1=c->nadd>1?sf_row(g,c->add_pc[1],c->add_sq[1]):NULL;
    const int16_t *s0=sf_row(g,c->sub_pc[0],c->sub_sq[0]),*s1=c->nsub>1?sf_row(g,c->sub_pc[1],c->sub_sq[1]):NULL;
    acc_upd(c->v[g],par->v[g],a0,a1,s0,s1); }
  c->computed=1; }

static void acc_refresh_root(Pos*p){
  int32_t t[2][128];
  for(int g=0;g<2;g++) for(int j=0;j<128;j++) t[g][j]=sf_b[j];
  for(int sq=0;sq<64;sq++){ int pc=p->board[sq]; if(pc==EMPTY) continue;
    for(int g=0;g<2;g++){ const int16_t*r=sf_row(g,pc,sq); for(int j=0;j<128;j++) t[g][j]+=r[j]; } }
  for(int g=0;g<2;g++) for(int j=0;j<128;j++) p->accs[0].v[g][j]=(int16_t)t[g][j];
  p->accs[0].computed=1; p->ai=0; }

static void acc_ensure(Pos*p){
  int top=p->ai; if(p->accs[top].computed) return;
  int j=top; while(j>0&&!p->accs[j].computed) j--;
  for(int k=j+1;k<=top;k++) acc_apply(&p->accs[k],&p->accs[k-1]); }

static void acc_rebase(Pos*p){
  if(sf_loaded&&sf_acc_ok){ acc_ensure(p); if(p->ai>0) p->accs[0]=p->accs[p->ai]; }
  p->ai=0; }

static int sf_finish(int64_t sum){
  float v=(float)((double)sum/(255.0*255.0*255.0)+sf_bias)*400;
  return (int)lroundf(MAX(-10000,MIN(10000,v))); }

static int sf_eval_scratch(const Pos*p){
  int32_t t[2][128];
  for(int g=0;g<2;g++) for(int j=0;j<128;j++) t[g][j]=sf_b[j];
  for(int sq=0;sq<64;sq++){ int pc=p->board[sq]; if(pc==EMPTY) continue;
    for(int g=0;g<2;g++){ const int16_t*r=sf_row(g,pc,sq); for(int j=0;j<128;j++) t[g][j]+=r[j]; } }
  int64_t sum=0;
  for(int c=0;c<2;c++) for(int j=0;j<128;j++){ int x=t[p->side^c][j]; x=MAX(0,MIN(255,x)); sum+=(int64_t)x*x*sf_o[c*128+j]; }
  return sf_finish(sum); }
static int sf_eval(Pos*p){
  if(!sf_acc_ok) return sf_eval_scratch(p);
  acc_ensure(p);
  const AccEntry*e=&p->accs[p->ai];
  return sf_finish(acc_out(e->v[p->side],e->v[p->side^1])); }

static inline void add_piece(Pos*p,int sq,int pc){ U64 b=1ULL<<sq; p->pieces[pc/6][pc%6]|=b; p->occ[pc/6]|=b;
  if(p->track) acc_rec_add(p,pc,sq); p->all|=b; p->board[sq]=pc; p->key^=z_piece[pc][sq]; }
static inline void del_piece(Pos*p,int sq){ int pc=p->board[sq]; U64 b=1ULL<<sq; p->pieces[pc/6][pc%6]&=~b;
  p->occ[pc/6]&=~b; if(p->track) acc_rec_sub(p,pc,sq); p->all&=~b; p->board[sq]=EMPTY; p->key^=z_piece[pc][sq]; }
static inline void move_piece(Pos*p,int f,int t){ int pc=p->board[f]; U64 b=(1ULL<<f)|(1ULL<<t);
  if(p->track){ acc_rec_sub(p,pc,f); acc_rec_add(p,pc,t); } p->pieces[pc/6][pc%6]^=b; p->occ[pc/6]^=b; p->all^=b; p->board[t]=pc; p->board[f]=EMPTY;
  p->key^=z_piece[pc][f]^z_piece[pc][t]; }

static int attacked(const Pos*p,int sq,int by){
  if(pawn_att[by^1][sq]&p->pieces[by][PAWN]) return 1;
  if(knight_att[sq]&p->pieces[by][KNIGHT]) return 1;
  if(king_att[sq]&p->pieces[by][KING]) return 1;
  if(bishop_attacks(sq,p->all)&(p->pieces[by][BISHOP]|p->pieces[by][QUEEN])) return 1;
  if(rook_attacks(sq,p->all)&(p->pieces[by][ROOK]|p->pieces[by][QUEEN])) return 1;
  return 0;
}
static void unmake_move(Pos*p,const Undo*u){
  Move m=u->move; int from=FROM(m),to=TO(m),fl=FLAG(m); p->side^=1; int us=p->side; p->ai--;
  if(fl==F_KCASTLE){ move_piece(p,to,from); move_piece(p,to-1,to+1); }
  else if(fl==F_QCASTLE){ move_piece(p,to,from); move_piece(p,to+1,to-2); }
  else if(fl==F_PROMO||fl==F_PROMO_CAPT){ del_piece(p,to); add_piece(p,from,us*6+PAWN); }
  else move_piece(p,to,from);
  if(u->captured!=EMPTY){ if(fl==F_EP) add_piece(p,to+(us==WHITE?-8:8),u->captured); else add_piece(p,to,u->captured); }
  p->castle=u->castle; p->ep=u->ep; p->half=u->half; p->full=u->full; p->key=u->key;
}
static int make_move(Pos*p,Move m,Undo*u){
  int from=FROM(m),to=TO(m),fl=FLAG(m),promo=PROMO(m),us=p->side,them=us^1;
  int type=p->board[from]%6;
  u->move=m; u->castle=p->castle; u->ep=p->ep; u->half=p->half; u->full=p->full; u->key=p->key; u->captured=EMPTY;
  p->key^=z_castle[p->castle]^z_ep[p->ep];
  acc_push(p); p->track=1;
  if(fl==F_EP){ int cs=to+(us==WHITE?-8:8); u->captured=p->board[cs]; del_piece(p,cs); move_piece(p,from,to); }
  else if(fl==F_KCASTLE){ move_piece(p,from,to); move_piece(p,to+1,to-1); }
  else if(fl==F_QCASTLE){ move_piece(p,from,to); move_piece(p,to-2,to+1); }
  else { if(p->board[to]!=EMPTY){ u->captured=p->board[to]; del_piece(p,to); }
    if(fl==F_PROMO||fl==F_PROMO_CAPT){ del_piece(p,from); add_piece(p,to,us*6+promo); } else move_piece(p,from,to); }
  p->track=0;
  p->half=(type==PAWN||u->captured!=EMPTY)?0:p->half+1;
  p->castle&=castle_mask[from]&castle_mask[to];
  p->ep=(fl==F_DPUSH)?from+(us==WHITE?8:-8):NO_EP;
  if(us==BLACK) p->full++;
  p->side=them; p->key^=z_castle[p->castle]^z_ep[p->ep]^z_side;
  if(attacked(p,lsb(p->pieces[us][KING]),them)){ unmake_move(p,u); return 0; }
  return 1;
}
static void make_null(Pos*p,Undo*u){ u->move=0; u->captured=EMPTY; u->castle=p->castle; u->ep=p->ep;
  u->half=p->half; u->full=p->full; u->key=p->key;
  p->key^=z_ep[p->ep]^z_ep[NO_EP]^z_side; p->ep=NO_EP; p->side^=1; p->half++; }
static void unmake_null(Pos*p,const Undo*u){ p->side^=1; p->castle=u->castle; p->ep=u->ep; p->half=u->half;
  p->full=u->full; p->key=u->key; }

static int opt_tweaks=1;
static inline void add_promos(MoveList*ml,int f,int t,int fl){
  ml->moves[ml->count++]=MOVE(f,t,QUEEN,fl); ml->moves[ml->count++]=MOVE(f,t,ROOK,fl);
  ml->moves[ml->count++]=MOVE(f,t,BISHOP,fl); ml->moves[ml->count++]=MOVE(f,t,KNIGHT,fl); }
static void gen_moves(const Pos*p,MoveList*ml,int mode){
  int us=p->side,them=us^1,caps=(mode==GEN_CAPT); U64 own=p->occ[us],enemy=p->occ[them]; ml->count=0;
  U64 pp=p->pieces[us][PAWN]; int up=us==WHITE?8:-8,start=us==WHITE?1:6,last=us==WHITE?7:0;
  while(pp){ int f=pop_lsb(&pp),t=f+up;
    if(t>=0&&t<64&&p->board[t]==EMPTY){
      if(RANK_OF(t)==last){ if(caps&&opt_tweaks) ml->moves[ml->count++]=MOVE(f,t,QUEEN,F_PROMO); else add_promos(ml,f,t,F_PROMO); }
      else if(!caps){ ml->moves[ml->count++]=MOVE(f,t,0,F_QUIET);
        if(RANK_OF(f)==start&&p->board[t+up]==EMPTY) ml->moves[ml->count++]=MOVE(f,t+up,0,F_DPUSH); } }
    U64 a=pawn_att[us][f]&enemy;
    while(a){ int t2=pop_lsb(&a); if(RANK_OF(t2)==last){ if(caps&&opt_tweaks) ml->moves[ml->count++]=MOVE(f,t2,QUEEN,F_PROMO_CAPT); else add_promos(ml,f,t2,F_PROMO_CAPT); }
      else ml->moves[ml->count++]=MOVE(f,t2,0,F_CAPT); }
    if(p->ep<64&&(pawn_att[us][f]&(1ULL<<p->ep))) ml->moves[ml->count++]=MOVE(f,p->ep,0,F_EP); }
  for(int t=KNIGHT;t<=QUEEN;t++){ U64 b=p->pieces[us][t];
    while(b){ int f=pop_lsb(&b);
      U64 a=t==KNIGHT?knight_att[f]:t==BISHOP?bishop_attacks(f,p->all):t==ROOK?rook_attacks(f,p->all):queen_attacks(f,p->all);
      a&=~own; if(caps) a&=enemy;
      while(a){ int to=pop_lsb(&a); ml->moves[ml->count++]=MOVE(f,to,0,p->board[to]==EMPTY?F_QUIET:F_CAPT); } } }
  int k=lsb(p->pieces[us][KING]); U64 a=king_att[k]&~own; if(caps) a&=enemy;
  while(a){ int to=pop_lsb(&a); ml->moves[ml->count++]=MOVE(k,to,0,p->board[to]==EMPTY?F_QUIET:F_CAPT); }
  if(!caps){
    if(us==WHITE){
      if((p->castle&1)&&p->board[5]==EMPTY&&p->board[6]==EMPTY&&p->board[7]==ROOK
        &&!attacked(p,4,BLACK)&&!attacked(p,5,BLACK)&&!attacked(p,6,BLACK)) ml->moves[ml->count++]=MOVE(4,6,0,F_KCASTLE);
      if((p->castle&2)&&p->board[1]==EMPTY&&p->board[2]==EMPTY&&p->board[3]==EMPTY&&p->board[0]==ROOK
        &&!attacked(p,4,BLACK)&&!attacked(p,3,BLACK)&&!attacked(p,2,BLACK)) ml->moves[ml->count++]=MOVE(4,2,0,F_QCASTLE);
    } else {
      if((p->castle&4)&&p->board[61]==EMPTY&&p->board[62]==EMPTY&&p->board[63]==6+ROOK
        &&!attacked(p,60,WHITE)&&!attacked(p,61,WHITE)&&!attacked(p,62,WHITE)) ml->moves[ml->count++]=MOVE(60,62,0,F_KCASTLE);
      if((p->castle&8)&&p->board[57]==EMPTY&&p->board[58]==EMPTY&&p->board[59]==EMPTY&&p->board[56]==6+ROOK
        &&!attacked(p,60,WHITE)&&!attacked(p,59,WHITE)&&!attacked(p,58,WHITE)) ml->moves[ml->count++]=MOVE(60,58,0,F_QCASTLE); }
  }
}
static int has_legal_move(Pos*p){ MoveList ml; gen_moves(p,&ml,GEN_ALL);
  for(int i=0;i<ml.count;i++){ Undo u; if(make_move(p,ml.moves[i],&u)){ unmake_move(p,&u); return 1; } } return 0; }

static int see(const Pos*p,Move m){
  int fl=FLAG(m);
  if(fl==F_QUIET||fl==F_DPUSH||fl==F_KCASTLE||fl==F_QCASTLE) return 0;
  int from=FROM(m),to=TO(m),us=p->side;
  int target=(fl==F_EP)?PAWN:(p->board[to]!=EMPTY?p->board[to]%6:-1);
  int gain[34],d=0,attacker=p->board[from]%6;
  gain[0]=target>=0?VAL[target]:0;
  U64 occ=p->all^(1ULL<<from);
  if(fl==F_EP) occ^=1ULL<<(to+(us==WHITE?-8:8));
  if(fl==F_PROMO||fl==F_PROMO_CAPT){ gain[0]+=VAL[PROMO(m)]-VAL[PAWN]; attacker=PROMO(m); }
  U64 diag=p->pieces[0][BISHOP]|p->pieces[1][BISHOP]|p->pieces[0][QUEEN]|p->pieces[1][QUEEN];
  U64 orth=p->pieces[0][ROOK]|p->pieces[1][ROOK]|p->pieces[0][QUEEN]|p->pieces[1][QUEEN];
  U64 kn=p->pieces[0][KNIGHT]|p->pieces[1][KNIGHT],kg=p->pieces[0][KING]|p->pieces[1][KING];
  int side=us^1;
  for(;;){
    d++; gain[d]=VAL[attacker]-gain[d-1];
    if(MAX(-gain[d-1],gain[d])<0) break;
    U64 att=((pawn_att[BLACK][to]&p->pieces[WHITE][PAWN])|(pawn_att[WHITE][to]&p->pieces[BLACK][PAWN])
      |(knight_att[to]&kn)|(king_att[to]&kg)|(bishop_attacks(to,occ)&diag)|(rook_attacks(to,occ)&orth))&occ;
    U64 mine=att&p->occ[side];
    if(!mine) break;
    int t; U64 b=0;
    for(t=PAWN;t<=KING;t++){ b=mine&p->pieces[side][t]; if(b) break; }
    if(t==KING&&(att&p->occ[side^1])) break;
    attacker=t; occ^=(b&(0ULL-b)); side^=1;
    if(d>=32) break;
  }
  while(--d) gain[d-1]=-MAX(-gain[d-1],gain[d]);
  return gain[0];
}

static const int MG_VAL[6]={100,320,330,500,950,0},EG_VAL[6]={120,310,340,540,930,0};
static const int PHASE[6]={0,1,1,2,4,0};
static const int PASSED_MG[8]={0,5,10,20,35,60,100,0},PASSED_EG[8]={0,10,25,45,75,115,165,0};
static const int MOB_MG[6]={0,4,5,2,1,0},MOB_EG[6]={0,4,5,4,2,0};
static const int KS_W[6]={0,22,20,40,70,0};
static const int PST_MG[6][64]={
{0,0,0,0,0,0,0,0, 50,50,50,50,50,50,50,50, 10,10,20,30,30,20,10,10, 5,5,10,25,25,10,5,5,
 0,0,0,20,20,0,0,0, 5,-5,-10,0,0,-10,-5,5, 5,10,10,-20,-20,10,10,5, 0,0,0,0,0,0,0,0},
{-50,-40,-30,-30,-30,-30,-40,-50, -40,-20,0,0,0,0,-20,-40, -30,0,10,15,15,10,0,-30, -30,5,15,20,20,15,5,-30,
 -30,0,15,20,20,15,0,-30, -30,5,10,15,15,10,5,-30, -40,-20,0,5,5,0,-20,-40, -50,-40,-30,-30,-30,-30,-40,-50},
{-20,-10,-10,-10,-10,-10,-10,-20, -10,0,0,0,0,0,0,-10, -10,0,5,10,10,5,0,-10, -10,5,5,10,10,5,5,-10,
 -10,0,10,10,10,10,0,-10, -10,10,10,10,10,10,10,-10, -10,5,0,0,0,0,5,-10, -20,-10,-10,-10,-10,-10,-10,-20},
{0,0,0,0,0,0,0,0, 5,10,10,10,10,10,10,5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5,
 -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, 0,0,0,5,5,0,0,0},
{-20,-10,-10,-5,-5,-10,-10,-20, -10,0,0,0,0,0,0,-10, -10,0,5,5,5,5,0,-10, -5,0,5,5,5,5,0,-5,
 0,0,5,5,5,5,0,-5, -10,5,5,5,5,5,0,-10, -10,0,5,0,0,0,0,-10, -20,-10,-10,-5,-5,-10,-10,-20},
{-30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30,
 -30,-40,-40,-50,-50,-40,-40,-30, -20,-30,-30,-40,-40,-30,-30,-20, -10,-20,-20,-20,-20,-20,-20,-10,
 20,20,0,0,0,0,20,20, 20,30,10,0,0,10,30,20}};
static const int PST_EG[6][64]={
{0,0,0,0,0,0,0,0, 80,80,80,80,80,80,80,80, 50,50,50,50,50,50,50,50, 30,30,30,30,30,30,30,30,
 20,20,20,20,20,20,20,20, 10,10,10,10,10,10,10,10, 10,10,10,10,10,10,10,10, 0,0,0,0,0,0,0,0},
{-50,-40,-30,-30,-30,-30,-40,-50, -40,-20,0,0,0,0,-20,-40, -30,0,10,15,15,10,0,-30, -30,5,15,20,20,15,5,-30,
 -30,0,15,20,20,15,0,-30, -30,5,10,15,15,10,5,-30, -40,-20,0,5,5,0,-20,-40, -50,-40,-30,-30,-30,-30,-40,-50},
{-20,-10,-10,-10,-10,-10,-10,-20, -10,0,0,0,0,0,0,-10, -10,0,5,10,10,5,0,-10, -10,5,5,10,10,5,5,-10,
 -10,0,10,10,10,10,0,-10, -10,10,10,10,10,10,10,-10, -10,5,0,0,0,0,5,-10, -20,-10,-10,-10,-10,-10,-10,-20},
{0,0,0,0,0,0,0,0, 5,10,10,10,10,10,10,5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5,
 -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, 0,0,0,5,5,0,0,0},
{-20,-10,-10,-5,-5,-10,-10,-20, -10,0,0,0,0,0,0,-10, -10,0,5,5,5,5,0,-10, -5,0,5,5,5,5,0,-5,
 0,0,5,5,5,5,0,-5, -10,5,5,5,5,5,0,-10, -10,0,5,0,0,0,0,-10, -20,-10,-10,-5,-5,-10,-10,-20},
{-50,-40,-30,-20,-20,-30,-40,-50, -30,-20,-10,0,0,-10,-20,-30, -30,-10,20,30,30,20,-10,-30,
 -30,-10,30,40,40,30,-10,-30, -30,-10,30,40,40,30,-10,-30, -30,-10,20,30,30,20,-10,-30,
 -30,-30,0,0,0,0,-30,-30, -50,-30,-30,-30,-30,-30,-30,-50}};

typedef struct { U64 att[6],all; } Att;
static void gen_att(const Pos*p,int c,Att*a){
  U64 pw=p->pieces[c][PAWN];
  a->att[PAWN]=c==WHITE?((pw<<7)&~FILE_H)|((pw<<9)&~FILE_A):((pw>>7)&~FILE_A)|((pw>>9)&~FILE_H);
  a->att[KNIGHT]=a->att[BISHOP]=a->att[ROOK]=a->att[QUEEN]=0;
  U64 b=p->pieces[c][KNIGHT]; while(b){ int s=pop_lsb(&b); a->att[KNIGHT]|=knight_att[s]; }
  b=p->pieces[c][BISHOP]|p->pieces[c][QUEEN]; while(b){ int s=pop_lsb(&b); a->att[BISHOP]|=bishop_attacks(s,p->all); }
  b=p->pieces[c][ROOK]|p->pieces[c][QUEEN]; while(b){ int s=pop_lsb(&b); a->att[ROOK]|=rook_attacks(s,p->all); }
  b=p->pieces[c][QUEEN]; while(b){ int s=pop_lsb(&b); a->att[QUEEN]|=queen_attacks(s,p->all); }
  a->att[KING]=king_att[lsb(p->pieces[c][KING])];
  a->all=a->att[PAWN]|a->att[KNIGHT]|a->att[BISHOP]|a->att[ROOK]|a->att[QUEEN]|a->att[KING];
}
#define PH_SIZE 65536
typedef struct { U64 key; U64 passed[2]; int mg[2],eg[2]; } PawnE;
static PawnE phash[PH_SIZE];
static void pawn_eval(const Pos*p,int*mg,int*eg,U64*passed){
  U64 key=0;
  for(int c=0;c<2;c++){ U64 b=p->pieces[c][PAWN]; while(b){ int s=pop_lsb(&b); key^=z_piece[c*6+PAWN][s]; } }
  PawnE*e=&phash[key&(PH_SIZE-1)];
  if(e->key==key){ for(int c=0;c<2;c++){ mg[c]+=e->mg[c]; eg[c]+=e->eg[c]; passed[c]=e->passed[c]; } return; }
  int m[2]={0,0},g[2]={0,0}; U64 ps[2]={0,0},pw[2]={p->pieces[0][PAWN],p->pieces[1][PAWN]};
  for(int c=0;c<2;c++){ U64 b=pw[c];
    while(b){ int s=pop_lsb(&b);
      if(front_span[c][s]&pw[c]){ m[c]-=8; g[c]-=14; }
      if(!(adj_files[s]&pw[c])){ m[c]-=14; g[c]-=12; }
      else if(!(adj_files[s]&front_span[c^1][s]&pw[c])&&(passed_span[c^1][s]&pw[c^1])){ m[c]-=8; g[c]-=6; }
      if(!(passed_span[c][s]&pw[c^1])){ ps[c]|=1ULL<<s;
        int adv=c==WHITE?RANK_OF(s):7-RANK_OF(s); m[c]+=PASSED_MG[adv]; g[c]+=PASSED_EG[adv]; } } }
  e->key=key; e->passed[0]=ps[0]; e->passed[1]=ps[1];
  for(int c=0;c<2;c++){ e->mg[c]=m[c]; e->eg[c]=g[c]; mg[c]+=m[c]; eg[c]+=g[c]; passed[c]=ps[c]; }
}
static int evaluate(Pos*p){
  if(sf_loaded&&opt_sf)return sf_eval(p);
  int mg[2]={0,0},eg[2]={0,0},phase=0;
  Att at[2]; gen_att(p,0,&at[0]); gen_att(p,1,&at[1]);
  U64 passed[2]; pawn_eval(p,mg,eg,passed);
  int ksq[2]={lsb(p->pieces[0][KING]),lsb(p->pieces[1][KING])};
  int openl=MIN(8,16-pcnt(p->pieces[0][PAWN]|p->pieces[1][PAWN]));
  for(int c=0;c<2;c++){
    int them=c^1; U64 own=p->occ[c];
    for(int t=PAWN;t<=KING;t++){ U64 b=p->pieces[c][t];
      while(b){ int sq=pop_lsb(&b),idx=c==WHITE?(sq^56):sq;
        mg[c]+=MG_VAL[t]+PST_MG[t][idx];
        eg[c]+=EG_VAL[t]+PST_EG[t][idx];
        phase+=PHASE[t];
        if(t==PAWN||t==KING) continue;
        U64 a=t==KNIGHT?knight_att[sq]:t==BISHOP?bishop_attacks(sq,p->all):t==ROOK?rook_attacks(sq,p->all):queen_attacks(sq,p->all);
        int n=pcnt(a&~own&~at[them].att[PAWN]); mg[c]+=MOB_MG[t]*n; eg[c]+=MOB_EG[t]*n;
        int rel=c==WHITE?RANK_OF(sq):7-RANK_OF(sq);
        U64 mv=a&~own;
        if(!mv&&rel>0){ mg[c]-=80; eg[c]-=80; }
        else if(pcnt(mv)<=2&&rel>1){ mg[c]-=25; eg[c]-=25; }
        if(t==KNIGHT||t==BISHOP){
          if(rel>=3&&rel<=5&&(at[c].att[PAWN]&(1ULL<<sq))&&!(passed_span[them][sq]&p->pieces[them][PAWN])){
            mg[c]+=t==KNIGHT?26:14; eg[c]+=t==KNIGHT?14:8; }
          if(t==BISHOP) mg[c]-=2*pcnt(p->pieces[c][PAWN]&(sqcolor[sq]?0x55AA55AA55AA55AAULL:0xAA55AA55AA55AA55ULL));
        }
        if(t==ROOK){
          int f=FILE_OF(sq);
          if(!(file_mask[f]&p->pieces[c][PAWN])) mg[c]+=(file_mask[f]&p->pieces[them][PAWN])?12:24;
          if(passed[them]&file_mask[f]) eg[c]+=18;
          if(rel==6&&(RANK_OF(ksq[them])==7||RANK_OF(ksq[them])==0)) mg[c]+=18;
        } } }
    if(pcnt(p->pieces[c][BISHOP])>=2){ mg[c]+=10+2*openl; eg[c]+=30+4*openl; }
    U64 zone=kzone[ksq[c]]; int danger=0,cnt=0;
    for(int t=KNIGHT;t<=QUEEN;t++){ int n=pcnt(at[them].att[t]&zone); cnt+=n; danger+=KS_W[t]*n; }
    if(!p->pieces[them][QUEEN]) danger/=2;
    danger+=20*(3-pcnt(shield[c][ksq[c]]&p->pieces[c][PAWN]));
    U64 safe=~at[them].all|(at[c].all&~at[them].all);
    U64 chk=(knight_att[ksq[them]]&p->pieces[c][KNIGHT])
           |(bishop_attacks(ksq[them],p->all)&(p->pieces[c][BISHOP]|p->pieces[c][QUEEN]))
           |(rook_attacks(ksq[them],p->all)&(p->pieces[c][ROOK]|p->pieces[c][QUEEN]));
    danger+=18*pcnt(chk&safe&~own);
    if(cnt>=2) mg[c]-=MIN(danger*danger/40,420);
    mg[c]+=22*pcnt(p->occ[them]&at[c].all&~at[them].all&~p->pieces[them][PAWN]);
    U64 pthr=at[c].att[PAWN]&p->occ[them]&~p->pieces[them][PAWN];
    mg[c]+=45*pcnt(pthr); eg[c]+=18*pcnt(pthr);
    int coord=0;
    for(int t=KNIGHT;t<=QUEEN;t++){ U64 b=p->pieces[c][t];
      while(b){ int sq=pop_lsb(&b);
        U64 a=t==KNIGHT?knight_att[sq]:t==BISHOP?bishop_attacks(sq,p->all):t==ROOK?rook_attacks(sq,p->all):queen_attacks(sq,p->all);
        coord+=pcnt(a&own&~p->pieces[c][PAWN]); } }
    mg[c]+=coord; eg[c]+=coord/2;
    U64 center=(rank_mask[2]|rank_mask[3]|rank_mask[4]|rank_mask[5])&(file_mask[2]|file_mask[3]|file_mask[4]|file_mask[5]);
    U64 home=c==WHITE?(rank_mask[0]|rank_mask[1]|rank_mask[2]):(rank_mask[7]|rank_mask[6]|rank_mask[5]);
    mg[c]+=2*pcnt(center&~at[them].att[PAWN]&home);
  }
  for(int c=0;c<2;c++){ U64 b=passed[c];
    while(b){ int s=pop_lsb(&b),stop=s+(c==WHITE?8:-8);
      if(stop<0||stop>63) continue;
      eg[c]+=10*(kdist[ksq[c^1]][stop]-kdist[ksq[c]][stop]);
      if(p->board[stop]!=EMPTY) eg[c]-=12;
      U64 behind=passed_span[c^1][s]&file_mask[FILE_OF(s)];
      if(p->pieces[c][ROOK]&behind) eg[c]+=20;
      if(p->pieces[c][QUEEN]&behind) eg[c]+=10; } }
  if(phase>24) phase=24;
  int mgs=mg[p->side]-mg[p->side^1],egs=eg[p->side]-eg[p->side^1];
  int scale=64,win=egs>0?p->side:p->side^1;
  if(!p->pieces[win][ROOK]&&!p->pieces[win][QUEEN]&&pcnt(p->pieces[win][PAWN])<=2
     &&pcnt(p->pieces[win][KNIGHT])+pcnt(p->pieces[win][BISHOP])<=1) scale=40;
  if(pcnt(p->pieces[0][BISHOP])==1&&pcnt(p->pieces[1][BISHOP])==1
     &&!p->pieces[0][KNIGHT]&&!p->pieces[1][KNIGHT]&&!p->pieces[0][ROOK]&&!p->pieces[1][ROOK]
     &&!p->pieces[0][QUEEN]&&!p->pieces[1][QUEEN]
     &&sqcolor[lsb(p->pieces[0][BISHOP])]!=sqcolor[lsb(p->pieces[1][BISHOP])]) scale=32;
  egs=egs*scale/64;
  int score=(mgs*phase+egs*(24-phase))/24;
  score=score*(200-MIN(p->half,100))/200;
  return score+12;
}

typedef struct { uint16_t key16,move16; int16_t score; int8_t depth; uint8_t gen; } TTE;
static TTE*tt=NULL; static size_t tt_clusters=0; static uint8_t tt_gen=0;
static void tt_alloc(int mb){ size_t bytes=(size_t)mb*1024*1024,n=1;
  while(n*2*4*sizeof(TTE)<=bytes) n*=2;
  if(n<1024) n=1024;
  TTE*nt=(TTE*)malloc(n*4*sizeof(TTE));
  if(!nt){
    if(tt){ printf("info string hash allocation of %d MB failed, keeping the current table\n",mb); return; }
    fprintf(stderr,"no memory\n"); exit(1); }
  free(tt); tt=nt; tt_clusters=n;
  memset(tt,0xFF,n*4*sizeof(TTE)); }
static void tt_clear(void){ memset(tt,0xFF,tt_clusters*4*sizeof(TTE)); tt_gen=0; }
static inline int to_tt(int s,int ply){ return s>=MATE_BND?s+ply:(s<=-MATE_BND?s-ply:s); }
static inline int from_tt(int s,int ply){ return s>=MATE_BND?s-ply:(s<=-MATE_BND?s+ply:s); }
static TTE*tt_probe(U64 key,int*hit){
  TTE*cl=&tt[(key&(tt_clusters-1))*4]; uint16_t k=(uint16_t)(key>>48);
  for(int i=0;i<4;i++) if(cl[i].key16==k&&cl[i].depth>=0&&cl[i].gen!=255){ *hit=1; return &cl[i]; }
  *hit=0; TTE*rep=cl;
  for(int i=1;i<4;i++){
    int a=cl[i].depth-((tt_gen-(cl[i].gen&63))&63)*4,b=rep->depth-((tt_gen-(rep->gen&63))&63)*4;
    if(a<b) rep=&cl[i]; }
  return rep;
}
static void tt_store(U64 key,int score,int depth,int flag,Move m,int ply){
  int hit; TTE*e=tt_probe(key,&hit);
  if(hit&&e->depth>depth+2&&(e->gen&63)==tt_gen) return;
  e->key16=(uint16_t)(key>>48); e->move16=(uint16_t)M16(m);
  e->score=(int16_t)to_tt(score,ply); e->depth=(int8_t)(depth<0?0:depth);
  e->gen=(uint8_t)((tt_gen&63)|(flag<<6));
}

static int64_t now_ms(void){
#ifdef _WIN32
  return (int64_t)GetTickCount();
#else
  struct timeval tv; gettimeofday(&tv,NULL); return (int64_t)tv.tv_sec*1000+tv.tv_usec/1000;
#endif
}
static int input_waiting(void){
#ifdef _WIN32
  HANDLE h=GetStdHandle(STD_INPUT_HANDLE); DWORD av=0;
  if(GetFileType(h)==FILE_TYPE_PIPE) return PeekNamedPipe(h,NULL,0,NULL,&av,NULL)?(av>0):0;
  return _kbhit();
#else
  fd_set fds; struct timeval tv={0,0}; FD_ZERO(&fds); FD_SET(0,&fds);
  return select(1,&fds,NULL,NULL,&tv)>0;
#endif
}
static char pending[8192]="";
static U64 nodes=0,nodes_limit=0;
static int stop_search=0,quit_flag=0,seldepth=0;
static int64_t t_start=0,t_soft=0,t_hard=0; static int time_limited=0;
static int opt_prune=1,opt_see=1,opt_cont=1,opt_overhead=30;
static int poll_input=1;
static void check_time(void){
  if(time_limited&&now_ms()-t_start>=t_hard) stop_search=1;
  if(nodes_limit&&nodes>=nodes_limit) stop_search=1;
  if(poll_input&&input_waiting()){ char line[8192],word[32]="";
    if(fgets(line,sizeof line,stdin)){
      sscanf(line,"%31s",word);
      if(!strcmp(word,"stop")) stop_search=1;
      else if(!strcmp(word,"quit")){ stop_search=1; quit_flag=1; }
      else if(!strcmp(word,"isready")){ printf("readyok\n"); fflush(stdout); }
      else if(!strcmp(word,"ponderhit")){   }
      else if(word[0]&&!pending[0]){ strncpy(pending,line,sizeof pending-1); pending[sizeof pending-1]=0; } } }
}

static U64 rep_hist[REP_MAX]; static int rep_n=0;
static int16_t history[2][64][64];
static int16_t contHist[12][64][12][64];
static int16_t contHist2[12][64][12][64];
static int16_t capHist[12][64][6];
static Move counter[12][64];
static Move killers[MAX_PLY][2];
static Move smove[MAX_PLY+2]; static int spiece[MAX_PLY+2]; static int seval[MAX_PLY+2];
static Move pv_table[MAX_PLY+1][MAX_PLY+1]; static int pv_length[MAX_PLY+1];

static int is_repetition(const Pos*p){ int lim=rep_n-1-p->half; if(lim<0) lim=0;
  for(int i=rep_n-3;i>=lim;i-=2) if(rep_hist[i]==p->key) return 1; return 0; }

static int fifty_score(Pos*p,int ply){
  if(attacked(p,lsb(p->pieces[p->side][KING]),p->side^1)&&!has_legal_move(p)) return -MATE+ply;
  return 0; }
static int insufficient(const Pos*p){
  if(p->pieces[0][PAWN]|p->pieces[1][PAWN]|p->pieces[0][ROOK]|p->pieces[1][ROOK]|p->pieces[0][QUEEN]|p->pieces[1][QUEEN]) return 0;
  int a=pcnt(p->pieces[0][KNIGHT])+pcnt(p->pieces[0][BISHOP]),b=pcnt(p->pieces[1][KNIGHT])+pcnt(p->pieces[1][BISHOP]);
  if(a<=1&&b<=1) return 1;
  if(a==1&&b==1&&p->pieces[0][BISHOP]&&p->pieces[1][BISHOP]
     &&sqcolor[lsb(p->pieces[0][BISHOP])]==sqcolor[lsb(p->pieces[1][BISHOP])]) return 1;
  return 0;
}
static inline int is_cap(Move m){ int f=FLAG(m); return f==F_CAPT||f==F_EP||f==F_PROMO_CAPT; }
static inline void upd(int16_t*h,int bonus){ int b=MIN(bonus,HMAX); *h+=(int16_t)(b-(int)(*h)*ABS(b)/HMAX); }

static void score_moves(const Pos*p,MoveList*ml,int*sc,int*sv,uint16_t ttm,int ply){
  Move prev=ply>0?smove[ply-1]:0; int pp=ply>0?spiece[ply-1]:EMPTY;
  for(int i=0;i<ml->count;i++){
    Move m=ml->moves[i]; int fl=FLAG(m); sv[i]=0;
    if(ttm&&M16(m)==ttm){ sc[i]=1<<28; continue; }
    if(fl==F_PROMO||fl==F_PROMO_CAPT){ sv[i]=opt_see?see(p,m):0;
      if(opt_tweaks) sc[i]=PROMO(m)==QUEEN?(1<<27)+100:(PROMO(m)==KNIGHT?(1<<24):-(1<<21));
      else sc[i]=(1<<27)+(PROMO(m)==QUEEN?100:0);
      continue; }
    if(is_cap(m)){
      int v=fl==F_EP?PAWN:p->board[TO(m)]%6,pc=p->board[FROM(m)];
      int s=opt_see?see(p,m):0; sv[i]=s;
      if(s>=-30) sc[i]=(1<<26)+VAL[v]*8+capHist[pc][TO(m)][v]/16;
      else sc[i]=-(1<<20)+VAL[v];
      continue; }
    if(m==killers[ply][0]){ sc[i]=1<<25; continue; }
    if(m==killers[ply][1]){ sc[i]=(1<<25)-1; continue; }
    if(opt_cont&&pp!=EMPTY&&m==counter[pp][TO(prev)]){ sc[i]=(1<<25)-2; continue; }
    int h=history[p->side][FROM(m)][TO(m)];
    if(opt_cont&&pp!=EMPTY) h+=contHist[pp][TO(prev)][p->board[FROM(m)]][TO(m)];
    if(opt_tweaks&&opt_cont&&ply>=2&&spiece[ply-2]!=EMPTY) h+=contHist2[spiece[ply-2]][TO(smove[ply-2])][p->board[FROM(m)]][TO(m)];
    sc[i]=h; }
}
static void pick_move(MoveList*ml,int*sc,int*sv,int i){
  int bi=i; for(int j=i+1;j<ml->count;j++) if(sc[j]>sc[bi]) bi=j;
  if(bi!=i){ Move tm=ml->moves[i]; ml->moves[i]=ml->moves[bi]; ml->moves[bi]=tm;
    int ts=sc[i]; sc[i]=sc[bi]; sc[bi]=ts; int tv=sv[i]; sv[i]=sv[bi]; sv[bi]=tv; }
}

static int qsearch(Pos*p,int alpha,int beta,int ply){
  if(stop_search) return 0;
  pv_length[ply]=ply; nodes++; if(ply>seldepth) seldepth=ply;
  if((nodes&1023)==0) check_time();
  if(ply>=MAX_PLY-1) return evaluate(p);
  if(p->half>=100) return fifty_score(p,ply);
  if(is_repetition(p)||insufficient(p)) return 0;
  int us=p->side,them=us^1;
  int in_check=attacked(p,lsb(p->pieces[us][KING]),them);
  int stand=-INF,best; MoveList ml;
  if(in_check){ best=-MATE+ply; gen_moves(p,&ml,GEN_ALL); }
  else{ stand=evaluate(p); best=stand;
    if(best>=beta) return best;
    if(best>alpha) alpha=best;
    gen_moves(p,&ml,GEN_CAPT); }
  int sc[256],sv[256]; score_moves(p,&ml,sc,sv,0,ply);
  int legal=0;
  for(int i=0;i<ml.count;i++){
    pick_move(&ml,sc,sv,i);
    Move m=ml.moves[i]; int fl=FLAG(m);
    if(!in_check){
      if(opt_see&&sv[i]<0&&fl!=F_PROMO&&fl!=F_PROMO_CAPT) continue;
      int v=fl==F_EP?PAWN:(p->board[TO(m)]!=EMPTY?p->board[TO(m)]%6:-1);
      if(v>=0&&fl!=F_PROMO&&fl!=F_PROMO_CAPT&&stand+VAL[v]+150<alpha) continue; }
    Undo u; if(!make_move(p,m,&u)) continue;
    legal++; smove[ply]=m; spiece[ply]=p->board[TO(m)];
    rep_hist[rep_n++]=p->key;
    int s=-qsearch(p,-beta,-alpha,ply+1);
    rep_n--; unmake_move(p,&u);
    if(stop_search) return 0;
    if(s>best) best=s;
    if(s>alpha) alpha=s;
    if(alpha>=beta) return best; }
  if(in_check&&legal==0) return -MATE+ply;
  return best;
}

static int search(Pos*p,int alpha,int beta,int depth,int ply,int can_null,Move excluded){
  if(stop_search) return 0;
  pv_length[ply]=ply;
  int is_pv=(beta-alpha>1);
  if(ply>0){
    if(p->half>=100) return fifty_score(p,ply);
    if(is_repetition(p)||insufficient(p)) return 0; }
  if(depth<=0) return qsearch(p,alpha,beta,ply);
  nodes++;
  if((nodes&1023)==0) check_time();
  if(ply>=MAX_PLY-1) return evaluate(p);
  int us=p->side,them=us^1;
  int in_check=attacked(p,lsb(p->pieces[us][KING]),them);
  if(in_check&&depth<40) depth++;
  if(alpha<-MATE+ply) alpha=-MATE+ply;
  if(beta>MATE-ply-1) beta=MATE-ply-1;
  if(alpha>=beta) return alpha;

  int hit; TTE*e=tt_probe(p->key,&hit);
  uint16_t ttm=0; int ttscore=0,ttdepth=-1,ttflag=TT_UPPER;
  if(hit){ ttm=e->move16; ttscore=from_tt(e->score,ply); ttdepth=e->depth; ttflag=e->gen>>6;
    if(!is_pv&&!excluded&&ply>0&&ttdepth>=depth){
      if(ttflag==TT_EXACT) return ttscore;
      if(ttflag==TT_LOWER&&ttscore>=beta) return ttscore;
      if(ttflag==TT_UPPER&&ttscore<=alpha) return ttscore; } }
  int se=in_check?-INF:evaluate(p);
  seval[ply]=se;
  int improving=(ply>=2&&seval[ply-2]!=-INF&&se!=-INF&&se>seval[ply-2]);
  int safe_beta=ABS(beta)<MATE_BND;

  if(opt_prune&&!is_pv&&!in_check&&!excluded&&safe_beta){
    if(depth==1&&se+220<alpha){ int s=qsearch(p,alpha,beta,ply); if(s<=alpha) return s; }
    if(depth<=6&&se-95*(depth-improving)>=beta) return se;
    if(can_null&&depth>=3&&ply>0&&se>=beta&&(p->occ[us]&~(p->pieces[us][PAWN]|p->pieces[us][KING]))){
      Undo u; make_null(p,&u); rep_hist[rep_n++]=p->key; smove[ply]=0; spiece[ply]=EMPTY;
      int R=3+depth/4+MIN(3,(se-beta)/200);
      int s=-search(p,-beta,-beta+1,depth-R,ply+1,0,0);
      rep_n--; unmake_null(p,&u);
      if(stop_search) return 0;
      if(s>=beta) return s>=MATE_BND?beta:s; }
    if(depth>=5){
      int pb=beta+110; MoveList cl; gen_moves(p,&cl,GEN_CAPT);
      int cs[256],cv[256]; score_moves(p,&cl,cs,cv,0,ply);
      int tried=0;
      for(int i=0;i<cl.count&&tried<4;i++){
        pick_move(&cl,cs,cv,i); Move m=cl.moves[i];
        if(opt_see&&cv[i]<0) continue;
        Undo u; if(!make_move(p,m,&u)) continue;
        tried++; rep_hist[rep_n++]=p->key; smove[ply]=m; spiece[ply]=p->board[TO(m)];
        int s=-search(p,-pb,-pb+1,depth-4,ply+1,1,0);
        rep_n--; unmake_move(p,&u);
        if(stop_search) return 0;
        if(s>=pb){ tt_store(p->key,s,depth-3,TT_LOWER,m,ply); return s; } } }
  }
  if(opt_prune&&depth>=4&&!ttm&&!excluded) depth--;

  MoveList ml; gen_moves(p,&ml,GEN_ALL);
  int sc[256],sv[256]; score_moves(p,&ml,sc,sv,ttm,ply);
  int best=-INF,legal=0,flag=TT_UPPER; Move bm=0;
  Move quiets[64]; int nq=0; Move caps_tried[32]; int ncap=0;
  int tt_cap=ttm&&p->board[TO(ttm)]!=EMPTY;
  int lmp=depth<16?lmp_thr[depth<0?0:depth][improving]:200;

  for(int i=0;i<ml.count;i++){
    pick_move(&ml,sc,sv,i);
    Move m=ml.moves[i];
    if(excluded&&M16(m)==M16(excluded)) continue;
    int fl=FLAG(m),quiet=!is_cap(m)&&fl!=F_PROMO;
    if(opt_prune&&!is_pv&&!in_check&&best>-MATE_BND&&depth<=8&&safe_beta){
      if(quiet&&legal>=lmp) continue;
      if(quiet&&depth<=5&&se+110+120*depth<=alpha) continue;
      if(!quiet&&opt_see&&fl!=F_PROMO&&fl!=F_PROMO_CAPT&&sv[i]<-90*depth) continue; }
    int ext=0;
    if(opt_prune&&!excluded&&ply>0&&depth>=8&&ttm&&M16(m)==ttm&&ttdepth>=depth-3
       &&ttflag!=TT_UPPER&&ABS(ttscore)<MATE_BND){
      int sb=ttscore-2*depth,sd=(depth-1)/2;
      if(search(p,sb-1,sb,sd,ply,0,m)<sb) ext=1; }
    Undo u; int movedpc=p->board[FROM(m)];
    if(!make_move(p,m,&u)) continue;
    legal++;
    int gives=attacked(p,lsb(p->pieces[them][KING]),us);
    smove[ply]=m; spiece[ply]=movedpc;
    rep_hist[rep_n++]=p->key;
    int nd=depth-1+ext,s;
    if(legal==1) s=-search(p,-beta,-alpha,nd,ply+1,1,0);
    else{
      int R=0;
      if(depth>=3&&legal>2+is_pv&&(quiet||sv[i]<0)){
        R=lmr_red[MIN(depth,MAX_PLY-1)][MIN(legal,255)];
        if(is_pv) R--;
        if(gives) R--;
        if(in_check) R--;
        if(!is_pv) R++;
        if(opt_tweaks){ if(!improving) R++; if(quiet&&tt_cap) R++; }
        if(quiet){ if(m==killers[ply][0]||m==killers[ply][1]) R--;
          if(opt_tweaks){
            int hs=history[us][FROM(m)][TO(m)];
            if(opt_cont&&ply>0&&spiece[ply-1]!=EMPTY) hs+=contHist[spiece[ply-1]][TO(smove[ply-1])][movedpc][TO(m)];
            if(opt_cont&&ply>1&&spiece[ply-2]!=EMPTY) hs+=contHist2[spiece[ply-2]][TO(smove[ply-2])][movedpc][TO(m)];
            int adj=hs/8192; adj=adj>2?2:(adj<-2?-2:adj); R-=adj; }
          else R-=history[us][FROM(m)][TO(m)]/6000; }
        else R++;
        R=MIN(R,nd-1); if(R<0) R=0; }
      s=-search(p,-alpha-1,-alpha,nd-R,ply+1,1,0);
      if(R>0&&s>alpha) s=-search(p,-alpha-1,-alpha,nd,ply+1,1,0);
      if(s>alpha&&s<beta) s=-search(p,-beta,-alpha,nd,ply+1,1,0); }
    rep_n--; unmake_move(p,&u);
    if(stop_search) return 0;
    if(quiet&&nq<64) quiets[nq++]=m;
    else if(!quiet&&is_cap(m)&&ncap<32) caps_tried[ncap++]=m;
    if(s>best){
      best=s; bm=m;
      if(s>alpha){
        alpha=s; flag=TT_EXACT;
        pv_table[ply][ply]=m;
        for(int j=ply+1;j<pv_length[ply+1];j++) pv_table[ply][j]=pv_table[ply+1][j];
        pv_length[ply]=pv_length[ply+1];
        if(s>=beta){
          flag=TT_LOWER;
          int bonus=MIN(16*depth*depth+96*depth,2000);
          int pp=ply>0?spiece[ply-1]:EMPTY, pt=ply>0?TO(smove[ply-1]):0;
          int pp2=ply>1?spiece[ply-2]:EMPTY, pt2=ply>1?TO(smove[ply-2]):0;
          int fu=opt_tweaks&&opt_cont&&pp2!=EMPTY;
          if(quiet){
            killers[ply][1]=killers[ply][0]; killers[ply][0]=m;
            upd(&history[us][FROM(m)][TO(m)],bonus);
            if(pp!=EMPTY){ counter[pp][pt]=m; if(opt_cont) upd(&contHist[pp][pt][movedpc][TO(m)],bonus); }
            if(fu) upd(&contHist2[pp2][pt2][movedpc][TO(m)],bonus);
            for(int j=0;j<nq-1;j++){ Move q=quiets[j];
              upd(&history[us][FROM(q)][TO(q)],-bonus);
              if(opt_cont&&pp!=EMPTY) upd(&contHist[pp][pt][p->board[FROM(q)]][TO(q)],-bonus);
              if(fu) upd(&contHist2[pp2][pt2][p->board[FROM(q)]][TO(q)],-bonus); }
          } else {
            int v=fl==F_EP?PAWN:(u.captured!=EMPTY?u.captured%6:PAWN);
            upd(&capHist[movedpc][TO(m)][v],bonus); }
          if(opt_tweaks){
            for(int j=0;j<ncap;j++){ Move c=caps_tried[j]; if(c==m) continue;
              int cv=FLAG(c)==F_EP?PAWN:p->board[TO(c)]%6;
              upd(&capHist[p->board[FROM(c)]][TO(c)][cv],-bonus); } }
          break; } } }
  }
  if(legal==0) return excluded?alpha:(in_check?-MATE+ply:0);
  if(!excluded) tt_store(p->key,best,depth,flag,bm,ply);
  return best;
}

typedef struct { unsigned char b[64], f,e; } FDFrame;
static FDFrame fd_hist[8]; static int fd_n=0, fd_loaded=0, opt_fd=0;
static struct {float emb[13][8],state[32][16],ep[65][8],iw[128][536],ib[128],wi[512][128],wh[512][128],bi[512],bh[512],ow[832][128],ob[832];} fd;
static int fd_code(int pc){return pc==EMPTY?0:pc+1;}
static void fd_push(FDFrame *h,int *n,const Pos*p){
 if(*n==8){memmove(h,h+1,7*sizeof(*h)); *n=7;}
 FDFrame *a=&h[(*n)++]; for(int i=0;i<64;i++)a->b[i]=fd_code(p->board[i^56]); a->f=p->side|(p->castle<<1); a->e=p->ep;
}
static int fd_valid(void){
 const unsigned char *b=(const unsigned char*)&fd;
 for(size_t i=0;i<sizeof fd;i+=4){float v;memcpy(&v,b+i,4);if(!isfinite(v))return 0;}
 return 1;
}
static char fd_source[1200]="unavailable";
static int fd_load_file(const char *path){
 char magic[8]; FILE*f=fopen(path,"rb"); if(!f)return 0;
 int ok=fread(magic,1,8,f)==8&&!memcmp(magic,"CEFD0001",8)&&fread(&fd,1,sizeof fd,f)==sizeof fd&&fgetc(f)==EOF;
 fclose(f);
 return ok&&fd_valid();
}
static void fd_load(void){
 char path[1200];
 for(int pass=0;pass<2&&!fd_loaded;pass++){
   if(pass==0&&!exe_dir[0])continue;
   snprintf(path,sizeof path,"%sweights/final_destination.bin",pass==0?exe_dir:"");
   if(fd_load_file(path)){fd_loaded=1;snprintf(fd_source,sizeof fd_source,"%s",path);}
 }
#ifdef CE_EMBEDDED
 if(!fd_loaded&&blob_size(ce_fd_start,ce_fd_end)==8+sizeof fd&&!memcmp(ce_fd_start,"CEFD0001",8)){
   memcpy(&fd,ce_fd_start+8,sizeof fd);
   if(fd_valid()){fd_loaded=1;snprintf(fd_source,sizeof fd_source,"embedded final_destination.bin");}
 }
#endif
}
static float fd_dot(const float*a,const float*b,int n){float s=0;for(int i=0;i<n;i++)s+=a[i]*b[i];return s;}
static float fd_sig(float x){return 1.f/(1.f+expf(-x));}
static void fd_predict(float*y){float h[128]={0},cell[128]={0},x[536],z[128],g[512];
 for(int t=0;t<8;t++){FDFrame*a=&fd_hist[t];for(int i=0;i<64;i++)memcpy(x+8*i,fd.emb[a->b[i]],8*sizeof(float));memcpy(x+512,fd.state[a->f],16*sizeof(float));memcpy(x+528,fd.ep[a->e],8*sizeof(float));
 for(int i=0;i<128;i++)z[i]=fd.ib[i]+fd_dot(fd.iw[i],x,536);
 for(int i=0;i<512;i++)g[i]=fd.bi[i]+fd.bh[i]+fd_dot(fd.wi[i],z,128)+fd_dot(fd.wh[i],h,128);
 for(int i=0;i<128;i++){cell[i]=fd_sig(g[128+i])*cell[i]+fd_sig(g[i])*tanhf(g[256+i]);h[i]=fd_sig(g[384+i])*tanhf(cell[i]);}}
 for(int i=0;i<832;i++)y[i]=fd.ob[i]+fd_dot(fd.ow[i],h,128);
}

typedef struct { Move move; int score; } RootMove;
static int search_root(Pos*p,RootMove*rm,int n,int depth,int alpha,int beta,Move*out,Move*pv,int*pvlen){
  int best=-INF,searched=0;
  for(int i=0;i<n;i++){
    Undo u; int pc=p->board[FROM(rm[i].move)];
    if(!make_move(p,rm[i].move,&u)){ rm[i].score=-INF; continue; }
    smove[0]=rm[i].move; spiece[0]=pc; rep_hist[rep_n++]=p->key;
    int s;
    if(searched==0) s=-search(p,-beta,-alpha,depth-1,1,1,0);
    else{ s=-search(p,-alpha-1,-alpha,depth-1,1,1,0);
      if(s>alpha&&s<beta) s=-search(p,-beta,-alpha,depth-1,1,1,0); }
    rep_n--; unmake_move(p,&u);
    if(stop_search) return best==-INF?0:best;
    searched++; rm[i].score=s;
    if(s>best){ best=s; *out=rm[i].move; pv[0]=rm[i].move; *pvlen=1;
      for(int j=1;j<pv_length[1]&&*pvlen<MAX_PLY;j++) pv[(*pvlen)++]=pv_table[1][j];
      if(s>alpha) alpha=s; }
    if(alpha>=beta) break; }
  for(int i=1;i<searched;i++){ RootMove t=rm[i]; int j=i-1;
    while(j>=0&&rm[j].score<t.score){ rm[j+1]=rm[j]; j--; } rm[j+1]=t; }
  return best;
}
static void move_str(Move m,char*b){ if(!m){ strcpy(b,"0000"); return; }
  b[0]='a'+FILE_OF(FROM(m)); b[1]='1'+RANK_OF(FROM(m)); b[2]='a'+FILE_OF(TO(m)); b[3]='1'+RANK_OF(TO(m));
  if(PROMO(m)){ b[4]="nbrq"[PROMO(m)-1]; b[5]=0; } else b[4]=0; }
static void print_info(int depth,int score,Move*pv,int pvlen){
  int64_t ms=now_ms()-t_start; if(ms<1) ms=1;
  printf("info depth %d seldepth %d ",depth,seldepth);
  if(score>=MATE_BND) printf("score mate %d ",(MATE-score+1)/2);
  else if(score<=-MATE_BND) printf("score mate %d ",-(MATE+score+1)/2);
  else printf("score cp %d ",score);
  printf("nodes %llu time %lld nps %llu pv",(unsigned long long)nodes,(long long)ms,
    (unsigned long long)(nodes*1000ULL/(U64)ms));
  for(int i=0;i<pvlen;i++){ char b[8]; move_str(pv[i],b); printf(" %s",b); }
  printf("\n"); fflush(stdout);
}
static Move think(Pos*p,int max_depth,int64_t soft,int64_t hard,int use_time,int verbose){
  acc_rebase(p);
  nodes=0; seldepth=0; stop_search=0; tt_gen=(uint8_t)((tt_gen+1)&63);
  for(int c=0;c<2;c++) for(int a=0;a<64;a++) for(int b=0;b<64;b++) history[c][a][b]/=2;
  memset(killers,0,sizeof killers);
  for(int i=0;i<MAX_PLY+2;i++){ seval[i]=-INF; smove[i]=0; spiece[i]=EMPTY; }
  t_start=now_ms(); t_soft=soft; t_hard=hard; time_limited=use_time;
  RootMove rm[256]; int n=0; MoveList ml; gen_moves(p,&ml,GEN_ALL);
  for(int i=0;i<ml.count;i++){ Undo u; if(!make_move(p,ml.moves[i],&u)) continue; unmake_move(p,&u);
    rm[n].move=ml.moves[i]; rm[n].score=-INF; n++; }
  if(n==0) return 0;
  if(opt_fd&&fd_loaded&&fd_n==8&&(!use_time||hard>=100)){
    FDFrame current[8]; int count=0; fd_push(current,&count,p);
    if(!memcmp(&current[0],&fd_hist[7],sizeof(FDFrame))){
      float logits[832],scores[256]; fd_predict(logits);
      for(int i=0;i<n;i++){Undo u; scores[i]=-1e30f; if(make_move(p,rm[i].move,&u)){float v=0;for(int j=0;j<64;j++)v+=logits[j*13+fd_code(p->board[j^56])];scores[i]=v;unmake_move(p,&u);}}
      for(int i=1;i<n;i++){RootMove r=rm[i];float v=scores[i];int j=i-1;while(j>=0&&scores[j]<v){rm[j+1]=rm[j];scores[j+1]=scores[j];j--;}rm[j+1]=r;scores[j+1]=v;}
      if(verbose)printf("info string FD root ordering applied\n");
    }
  }
  Move best=rm[0].move,pv[MAX_PLY]; int pvlen=1,best_score=0; pv[0]=best;
  if(max_depth>MAX_PLY-2) max_depth=MAX_PLY-2;
  Move prev_best=0; int stable=0,prev_score=0;
  for(int depth=1;depth<=max_depth;depth++){
    int alpha=-INF,beta=INF,asp=22,score=0;
    if(depth>=4&&ABS(best_score)<MATE_BND){ alpha=best_score-asp; beta=best_score+asp; }
    for(;;){
      score=search_root(p,rm,n,depth,alpha,beta,&best,pv,&pvlen);
      if(stop_search) break;
      if(score<=alpha){ alpha-=asp; asp*=2; if(alpha<-INF) alpha=-INF; }
      else if(score>=beta){ beta+=asp; asp*=2; if(beta>INF) beta=INF; }
      else break;
      if(asp>4000){ alpha=-INF; beta=INF; } }
    if(!stop_search) best_score=score;
    if(verbose) print_info(depth,best_score,pv,pvlen);
    if(stop_search) break;
    if(best==prev_best) stable++; else stable=0;
    prev_best=best;
    if(use_time){
      int64_t el=now_ms()-t_start;
      int64_t lim=t_soft*(stable>=4?70:100)/100;
      if(depth>=6&&best_score<prev_score-30) lim=lim*13/10;
      if(el>=lim) break; }
    prev_score=best_score;
    if(best_score>=MATE_BND&&depth>=(MATE-best_score)+2) break; }
  return best;
}

typedef enum {
    ANALYZER_DIAMOND,
    ANALYZER_STRONG,
    ANALYZER_BEST,
    ANALYZER_GOOD,
    ANALYZER_INACCURACY,
    ANALYZER_MISTAKE,
    ANALYZER_MISSED,
    ANALYZER_BLUNDER
} AnalyzerCategory;

#define ANALYZER_MAX_MOVES 256
typedef struct {
    Move move;
    int score_cp;
    int loss_cp;
    unsigned char gives_check;
    unsigned char is_capture;
    unsigned char is_sacrifice;
    AnalyzerCategory category;
} AnalyzerMove;

typedef struct {
    int depth;
    int count;
    int best_score_cp;
    AnalyzerMove moves[ANALYZER_MAX_MOVES];
} AnalyzerResult;

const char *analyzer_category_name(AnalyzerCategory category);
const AnalyzerResult *analyzer_results(void);
int analyzer_analyze(Pos *position, int depth);
void analyzer_print_table(void);

static Pos pos;
static int type_of_char(char c){ switch(tolower(c)){ case 'p':return PAWN; case 'n':return KNIGHT;
  case 'b':return BISHOP; case 'r':return ROOK; case 'q':return QUEEN; case 'k':return KING; } return -1; }

static char *next_token(char **cursor){
  if(!cursor||!*cursor) return NULL;
  char *s=*cursor;
  while(*s&&isspace((unsigned char)*s)) s++;
  if(!*s){ *cursor=s; return NULL; }
  char *begin=s;
  while(*s&&!isspace((unsigned char)*s)) s++;
  if(*s) *s++=0;
  *cursor=s;
  return begin;
}
static int parse_nonnegative(const char*s,int min_value,int*out){
  if(!s||!*s) return 0;
  char *end=NULL; long v=strtol(s,&end,10);
  if(*end||v<min_value||v>2147483647L) return 0;
  *out=(int)v; return 1;
}
static int parse_fen(Pos*p,const char*fen){
  char tmp[512];
  if(!fen||strlen(fen)>=sizeof tmp) return 0;
  strcpy(tmp,fen);
  char *tok[6]; int nt=0; char *cur=tmp,*t;
  while((t=next_token(&cur))!=NULL){
    if(nt>=6) return 0;
    tok[nt++]=t;
  }
  if(nt<4) return 0;
  if(strcmp(tok[1],"w")&&strcmp(tok[1],"b")) return 0;

  Pos q; memset(&q,0,sizeof q);
  for(int sq=0;sq<64;sq++) q.board[sq]=EMPTY;
  q.ep=NO_EP;
  int rank=7,file=0,ranks=1;
  for(const char *s=tok[0];*s;s++){
    if(*s=='/'){
      if(file!=8||rank<=0) return 0;
      rank--; file=0; ranks++;
    }else if(*s>='1'&&*s<='8'){
      file+=*s-'0';
      if(file>8) return 0;
    }else{
      int ty=type_of_char(*s);
      if(ty<0||file>=8||rank<0) return 0;
      add_piece(&q,rank*8+file,(isupper((unsigned char)*s)?WHITE:BLACK)*6+ty);
      file++;
    }
  }
  if(rank!=0||file!=8||ranks!=8) return 0;

  q.side=tok[1][0]=='b'?BLACK:WHITE;
  if(strcmp(tok[2],"-")){
    for(const char*s=tok[2];*s;s++){
      int bit=*s=='K'?1:*s=='Q'?2:*s=='k'?4:*s=='q'?8:0;
      if(!bit||(q.castle&bit)) return 0;
      q.castle|=bit;
    }
  }
  if(strcmp(tok[3],"-")){
    if(strlen(tok[3])!=2||tok[3][0]<'a'||tok[3][0]>'h'||tok[3][1]<'1'||tok[3][1]>'8') return 0;
    q.ep=(tok[3][0]-'a')+(tok[3][1]-'1')*8;
    if(RANK_OF(q.ep)!=(q.side==WHITE?5:2)) q.ep=NO_EP;
  }
  q.half=0; q.full=1;
  if(nt>4&&!parse_nonnegative(tok[4],0,&q.half)) return 0;
  if(nt>5&&!parse_nonnegative(tok[5],1,&q.full)) return 0;
  if(pcnt(q.pieces[WHITE][KING])!=1||pcnt(q.pieces[BLACK][KING])!=1) return 0;
  if(pcnt(q.all)>32) return 0;
  if(q.side==BLACK) q.key^=z_side;
  q.key^=z_castle[q.castle]^z_ep[q.ep];
  if(sf_loaded&&sf_acc_ok) acc_refresh_root(&q);
  *p=q;
  return 1;
}
static void set_startpos(Pos*p){ parse_fen(p,"rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1"); }
static void print_board(const Pos*p){ printf("\n");
  for(int r=7;r>=0;r--){ printf(" %d ",r+1);
    for(int f=0;f<8;f++){ int pc=p->board[r*8+f]; char c=pc==EMPTY?'.':"PNBRQK"[pc%6];
      if(pc!=EMPTY&&pc/6==BLACK) c=(char)tolower(c); printf(" %c",c); } printf("\n"); }
  printf("    a b c d e f g h\n  %s\n",p->side==WHITE?"White to move":"Black to move"); fflush(stdout); }
static Move parse_move(Pos*p,const char*s){
  if(!s) return 0;
  size_t len=strlen(s);
  if(len!=4&&len!=5) return 0;
  if(s[0]<'a'||s[0]>'h'||s[2]<'a'||s[2]>'h'||s[1]<'1'||s[1]>'8'||s[3]<'1'||s[3]>'8') return 0;
  int from=(s[0]-'a')+(s[1]-'1')*8,to=(s[2]-'a')+(s[3]-'1')*8;
  int promo=0;
  if(len==5){
    switch((char)tolower((unsigned char)s[4])){
      case 'n': promo=KNIGHT; break;
      case 'b': promo=BISHOP; break;
      case 'r': promo=ROOK; break;
      case 'q': promo=QUEEN; break;
      default: return 0;
    }
  }
  MoveList ml; gen_moves(p,&ml,GEN_ALL);
  for(int i=0;i<ml.count;i++){
    Move m=ml.moves[i];
    if(FROM(m)!=from||TO(m)!=to) continue;
    if(PROMO(m)){ if(len!=5||promo!=PROMO(m)) continue; }
    else if(len!=4) continue;
    Undo u;
    if(make_move(p,m,&u)){ unmake_move(p,&u); return m; }
  }
  return 0;
}
static U64 perft(Pos*p,int d){ if(d==0) return 1; MoveList ml; gen_moves(p,&ml,GEN_ALL); U64 n=0;
  for(int i=0;i<ml.count;i++){ Undo u; if(!make_move(p,ml.moves[i],&u)) continue; n+=perft(p,d-1); unmake_move(p,&u); }
  return n; }
static void play_mode(Pos*p,int human){
  print_board(p);
  for(;;){
    if(p->side==human){ char s[64]; printf("Your move: "); fflush(stdout);
      if(!fgets(s,sizeof s,stdin)) return; s[strcspn(s,"\r\n")]=0;
      if(!strcmp(s,"quit")) return; Move m=parse_move(p,s);
      if(!m){ printf("Invalid move\n"); continue; }
      Undo u; make_move(p,m,&u); rep_hist[rep_n++]=p->key; }
    else{ nodes_limit=0; Move m=think(p,MAX_PLY-2,900,1200,1,0);
      if(!m){ printf("Game over\n"); print_board(p); return; }
      Undo u; make_move(p,m,&u); rep_hist[rep_n++]=p->key;
      char b[8]; move_str(m,b); printf("Engine: %s\n",b); }
    print_board(p);
    if(!has_legal_move(p)){ printf(attacked(p,lsb(p->pieces[p->side][KING]),p->side^1)?"Checkmate\n":"Stalemate\n"); return; }
    if(p->half>=100){ printf("Draw by fifty-move rule\n"); return; } }
}

static const U64 poly_rnd[781]={
  0x9d39247e33776d41ULL,0x2af7398005aaa5c7ULL,0x44db015024623547ULL,0x9c15f73e62a76ae2ULL,
  0x75834465489c0c89ULL,0x3290ac3a203001bfULL,0x0fbbad1f61042279ULL,0xe83a908ff2fb60caULL,
  0x0d7e765d58755c10ULL,0x1a083822ceafe02dULL,0x9605d5f0e25ec3b0ULL,0xd021ff5cd13a2ed5ULL,
  0x40bdf15d4a672e32ULL,0x011355146fd56395ULL,0x5db4832046f3d9e5ULL,0x239f8b2d7ff719ccULL,
  0x05d1a1ae85b49aa1ULL,0x679f848f6e8fc971ULL,0x7449bbff801fed0bULL,0x7d11cdb1c3b7adf0ULL,
  0x82c7709e781eb7ccULL,0xf3218f1c9510786cULL,0x331478f3af51bbe6ULL,0x4bb38de5e7219443ULL,
  0xaa649c6ebcfd50fcULL,0x8dbd98a352afd40bULL,0x87d2074b81d79217ULL,0x19f3c751d3e92ae1ULL,
  0xb4ab30f062b19abfULL,0x7b0500ac42047ac4ULL,0xc9452ca81a09d85dULL,0x24aa6c514da27500ULL,
  0x4c9f34427501b447ULL,0x14a68fd73c910841ULL,0xa71b9b83461cbd93ULL,0x03488b95b0f1850fULL,
  0x637b2b34ff93c040ULL,0x09d1bc9a3dd90a94ULL,0x3575668334a1dd3bULL,0x735e2b97a4c45a23ULL,
  0x18727070f1bd400bULL,0x1fcbacd259bf02e7ULL,0xd310a7c2ce9b6555ULL,0xbf983fe0fe5d8244ULL,
  0x9f74d14f7454a824ULL,0x51ebdc4ab9ba3035ULL,0x5c82c505db9ab0faULL,0xfcf7fe8a3430b241ULL,
  0x3253a729b9ba3ddeULL,0x8c74c368081b3075ULL,0xb9bc6c87167c33e7ULL,0x7ef48f2b83024e20ULL,
  0x11d505d4c351bd7fULL,0x6568fca92c76a243ULL,0x4de0b0f40f32a7b8ULL,0x96d693460cc37e5dULL,
  0x42e240cb63689f2fULL,0x6d2bdcdae2919661ULL,0x42880b0236e4d951ULL,0x5f0f4a5898171bb6ULL,
  0x39f890f579f92f88ULL,0x93c5b5f47356388bULL,0x63dc359d8d231b78ULL,0xec16ca8aea98ad76ULL,
  0x5355f900c2a82dc7ULL,0x07fb9f855a997142ULL,0x5093417aa8a7ed5eULL,0x7bcbc38da25a7f3cULL,
  0x19fc8a768cf4b6d4ULL,0x637a7780decfc0d9ULL,0x8249a47aee0e41f7ULL,0x79ad695501e7d1e8ULL,
  0x14acbaf4777d5776ULL,0xf145b6beccdea195ULL,0xdabf2ac8201752fcULL,0x24c3c94df9c8d3f6ULL,
  0xbb6e2924f03912eaULL,0x0ce26c0b95c980d9ULL,0xa49cd132bfbf7cc4ULL,0xe99d662af4243939ULL,
  0x27e6ad7891165c3fULL,0x8535f040b9744ff1ULL,0x54b3f4fa5f40d873ULL,0x72b12c32127fed2bULL,
  0xee954d3c7b411f47ULL,0x9a85ac909a24eaa1ULL,0x70ac4cd9f04f21f5ULL,0xf9b89d3e99a075c2ULL,
  0x87b3e2b2b5c907b1ULL,0xa366e5b8c54f48b8ULL,0xae4a9346cc3f7cf2ULL,0x1920c04d47267bbdULL,
  0x87bf02c6b49e2ae9ULL,0x092237ac237f3859ULL,0xff07f64ef8ed14d0ULL,0x8de8dca9f03cc54eULL,
  0x9c1633264db49c89ULL,0xb3f22c3d0b0b38edULL,0x390e5fb44d01144bULL,0x5bfea5b4712768e9ULL,
  0x1e1032911fa78984ULL,0x9a74acb964e78cb3ULL,0x4f80f7a035dafb04ULL,0x6304d09a0b3738c4ULL,
  0x2171e64683023a08ULL,0x5b9b63eb9ceff80cULL,0x506aacf489889342ULL,0x1881afc9a3a701d6ULL,
  0x6503080440750644ULL,0xdfd395339cdbf4a7ULL,0xef927dbcf00c20f2ULL,0x7b32f7d1e03680ecULL,
  0xb9fd7620e7316243ULL,0x05a7e8a57db91b77ULL,0xb5889c6e15630a75ULL,0x4a750a09ce9573f7ULL,
  0xcf464cec899a2f8aULL,0xf538639ce705b824ULL,0x3c79a0ff5580ef7fULL,0xede6c87f8477609dULL,
  0x799e81f05bc93f31ULL,0x86536b8cf3428a8cULL,0x97d7374c60087b73ULL,0xa246637cff328532ULL,
  0x043fcae60cc0eba0ULL,0x920e449535dd359eULL,0x70eb093b15b290ccULL,0x73a1921916591cbdULL,
  0x56436c9fe1a1aa8dULL,0xefac4b70633b8f81ULL,0xbb215798d45df7afULL,0x45f20042f24f1768ULL,
  0x930f80f4e8eb7462ULL,0xff6712ffcfd75ea1ULL,0xae623fd67468aa70ULL,0xdd2c5bc84bc8d8fcULL,
  0x7eed120d54cf2dd9ULL,0x22fe545401165f1cULL,0xc91800e98fb99929ULL,0x808bd68e6ac10365ULL,
  0xdec468145b7605f6ULL,0x1bede3a3aef53302ULL,0x43539603d6c55602ULL,0xaa969b5c691ccb7aULL,
  0xa87832d392efee56ULL,0x65942c7b3c7e11aeULL,0xded2d633cad004f6ULL,0x21f08570f420e565ULL,
  0xb415938d7da94e3cULL,0x91b859e59ecb6350ULL,0x10cff333e0ed804aULL,0x28aed140be0bb7ddULL,
  0xc5cc1d89724fa456ULL,0x5648f680f11a2741ULL,0x2d255069f0b7dab3ULL,0x9bc5a38ef729abd4ULL,
  0xef2f054308f6a2bcULL,0xaf2042f5cc5c2858ULL,0x480412bab7f5be2aULL,0xaef3af4a563dfe43ULL,
  0x19afe59ae451497fULL,0x52593803dff1e840ULL,0xf4f076e65f2ce6f0ULL,0x11379625747d5af3ULL,
  0xbce5d2248682c115ULL,0x9da4243de836994fULL,0x066f70b33fe09017ULL,0x4dc4de189b671a1cULL,
  0x51039ab7712457c3ULL,0xc07a3f80c31fb4b4ULL,0xb46ee9c5e64a6e7cULL,0xb3819a42abe61c87ULL,
  0x21a007933a522a20ULL,0x2df16f761598aa4fULL,0x763c4a1371b368fdULL,0xf793c46702e086a0ULL,
  0xd7288e012aeb8d31ULL,0xde336a2a4bc1c44bULL,0x0bf692b38d079f23ULL,0x2c604a7a177326b3ULL,
  0x4850e73e03eb6064ULL,0xcfc447f1e53c8e1bULL,0xb05ca3f564268d99ULL,0x9ae182c8bc9474e8ULL,
  0xa4fc4bd4fc5558caULL,0xe755178d58fc4e76ULL,0x69b97db1a4c03dfeULL,0xf9b5b7c4acc67c96ULL,
  0xfc6a82d64b8655fbULL,0x9c684cb6c4d24417ULL,0x8ec97d2917456ed0ULL,0x6703df9d2924e97eULL,
  0xc547f57e42a7444eULL,0x78e37644e7cad29eULL,0xfe9a44e9362f05faULL,0x08bd35cc38336615ULL,
  0x9315e5eb3a129aceULL,0x94061b871e04df75ULL,0xdf1d9f9d784ba010ULL,0x3bba57b68871b59dULL,
  0xd2b7adeeded1f73fULL,0xf7a255d83bc373f8ULL,0xd7f4f2448c0ceb81ULL,0xd95be88cd210ffa7ULL,
  0x336f52f8ff4728e7ULL,0xa74049dac312ac71ULL,0xa2f61bb6e437fdb5ULL,0x4f2a5cb07f6a35b3ULL,
  0x87d380bda5bf7859ULL,0x16b9f7e06c453a21ULL,0x7ba2484c8a0fd54eULL,0xf3a678cad9a2e38cULL,
  0x39b0bf7dde437ba2ULL,0xfcaf55c1bf8a4424ULL,0x18fcf680573fa594ULL,0x4c0563b89f495ac3ULL,
  0x40e087931a00930dULL,0x8cffa9412eb642c1ULL,0x68ca39053261169fULL,0x7a1ee967d27579e2ULL,
  0x9d1d60e5076f5b6fULL,0x3810e399b6f65ba2ULL,0x32095b6d4ab5f9b1ULL,0x35cab62109dd038aULL,
  0xa90b24499fcfafb1ULL,0x77a225a07cc2c6bdULL,0x513e5e634c70e331ULL,0x4361c0ca3f692f12ULL,
  0xd941aca44b20a45bULL,0x528f7c8602c5807bULL,0x52ab92beb9613989ULL,0x9d1dfa2efc557f73ULL,
  0x722ff175f572c348ULL,0x1d1260a51107fe97ULL,0x7a249a57ec0c9ba2ULL,0x04208fe9e8f7f2d6ULL,
  0x5a110c6058b920a0ULL,0x0cd9a497658a5698ULL,0x56fd23c8f9715a4cULL,0x284c847b9d887aaeULL,
  0x04feabfbbdb619cbULL,0x742e1e651c60ba83ULL,0x9a9632e65904ad3cULL,0x881b82a13b51b9e2ULL,
  0x506e6744cd974924ULL,0xb0183db56ffc6a79ULL,0x0ed9b915c66ed37eULL,0x5e11e86d5873d484ULL,
  0xf678647e3519ac6eULL,0x1b85d488d0f20cc5ULL,0xdab9fe6525d89021ULL,0x0d151d86adb73615ULL,
  0xa865a54edcc0f019ULL,0x93c42566aef98ffbULL,0x99e7afeabe000731ULL,0x48cbff086ddf285aULL,
  0x7f9b6af1ebf78bafULL,0x58627e1a149bba21ULL,0x2cd16e2abd791e33ULL,0xd363eff5f0977996ULL,
  0x0ce2a38c344a6eedULL,0x1a804aadb9cfa741ULL,0x907f30421d78c5deULL,0x501f65edb3034d07ULL,
  0x37624ae5a48fa6e9ULL,0x957baf61700cff4eULL,0x3a6c27934e31188aULL,0xd49503536abca345ULL,
  0x088e049589c432e0ULL,0xf943aee7febf21b8ULL,0x6c3b8e3e336139d3ULL,0x364f6ffa464ee52eULL,
  0xd60f6dcedc314222ULL,0x56963b0dca418fc0ULL,0x16f50edf91e513afULL,0xef1955914b609f93ULL,
  0x565601c0364e3228ULL,0xecb53939887e8175ULL,0xbac7a9a18531294bULL,0xb344c470397bba52ULL,
  0x65d34954daf3cebdULL,0xb4b81b3fa97511e2ULL,0xb422061193d6f6a7ULL,0x071582401c38434dULL,
  0x7a13f18bbedc4ff5ULL,0xbc4097b116c524d2ULL,0x59b97885e2f2ea28ULL,0x99170a5dc3115544ULL,
  0x6f423357e7c6a9f9ULL,0x325928ee6e6f8794ULL,0xd0e4366228b03343ULL,0x565c31f7de89ea27ULL,
  0x30f5611484119414ULL,0xd873db391292ed4fULL,0x7bd94e1d8e17debcULL,0xc7d9f16864a76e94ULL,
  0x947ae053ee56e63cULL,0xc8c93882f9475f5fULL,0x3a9bf55ba91f81caULL,0xd9a11fbb3d9808e4ULL,
  0x0fd22063edc29fcaULL,0xb3f256d8aca0b0b9ULL,0xb03031a8b4516e84ULL,0x35dd37d5871448afULL,
  0xe9f6082b05542e4eULL,0xebfafa33d7254b59ULL,0x9255abb50d532280ULL,0xb9ab4ce57f2d34f3ULL,
  0x693501d628297551ULL,0xc62c58f97dd949bfULL,0xcd454f8f19c5126aULL,0xbbe83f4ecc2bdecbULL,
  0xdc842b7e2819e230ULL,0xba89142e007503b8ULL,0xa3bc941d0a5061cbULL,0xe9f6760e32cd8021ULL,
  0x09c7e552bc76492fULL,0x852f54934da55cc9ULL,0x8107fccf064fcf56ULL,0x098954d51fff6580ULL,
  0x23b70edb1955c4bfULL,0xc330de426430f69dULL,0x4715ed43e8a45c0aULL,0xa8d7e4dab780a08dULL,
  0x0572b974f03ce0bbULL,0xb57d2e985e1419c7ULL,0xe8d9ecbe2cf3d73fULL,0x2fe4b17170e59750ULL,
  0x11317ba87905e790ULL,0x7fbf21ec8a1f45ecULL,0x1725cabfcb045b00ULL,0x964e915cd5e2b207ULL,
  0x3e2b8bcbf016d66dULL,0xbe7444e39328a0acULL,0xf85b2b4fbcde44b7ULL,0x49353fea39ba63b1ULL,
  0x1dd01aafcd53486aULL,0x1fca8a92fd719f85ULL,0xfc7c95d827357afaULL,0x18a6a990c8b35ebdULL,
  0xcccb7005c6b9c28dULL,0x3bdbb92c43b17f26ULL,0xaa70b5b4f89695a2ULL,0xe94c39a54a98307fULL,
  0xb7a0b174cff6f36eULL,0xd4dba84729af48adULL,0x2e18bc1ad9704a68ULL,0x2de0966daf2f8b1cULL,
  0xb9c11d5b1e43a07eULL,0x64972d68dee33360ULL,0x94628d38d0c20584ULL,0xdbc0d2b6ab90a559ULL,
  0xd2733c4335c6a72fULL,0x7e75d99d94a70f4dULL,0x6ced1983376fa72bULL,0x97fcaacbf030bc24ULL,
  0x7b77497b32503b12ULL,0x8547eddfb81ccb94ULL,0x79999cdff70902cbULL,0xcffe1939438e9b24ULL,
  0x829626e3892d95d7ULL,0x92fae24291f2b3f1ULL,0x63e22c147b9c3403ULL,0xc678b6d860284a1cULL,
  0x5873888850659ae7ULL,0x0981dcd296a8736dULL,0x9f65789a6509a440ULL,0x9ff38fed72e9052fULL,
  0xe479ee5b9930578cULL,0xe7f28ecd2d49eecdULL,0x56c074a581ea17feULL,0x5544f7d774b14aefULL,
  0x7b3f0195fc6f290fULL,0x12153635b2c0cf57ULL,0x7f5126dbba5e0ca7ULL,0x7a76956c3eafb413ULL,
  0x3d5774a11d31ab39ULL,0x8a1b083821f40cb4ULL,0x7b4a38e32537df62ULL,0x950113646d1d6e03ULL,
  0x4da8979a0041e8a9ULL,0x3bc36e078f7515d7ULL,0x5d0a12f27ad310d1ULL,0x7f9d1a2e1ebe1327ULL,
  0xda3a361b1c5157b1ULL,0xdcdd7d20903d0c25ULL,0x36833336d068f707ULL,0xce68341f79893389ULL,
  0xab9090168dd05f34ULL,0x43954b3252dc25e5ULL,0xb438c2b67f98e5e9ULL,0x10dcd78e3851a492ULL,
  0xdbc27ab5447822bfULL,0x9b3cdb65f82ca382ULL,0xb67b7896167b4c84ULL,0xbfced1b0048eac50ULL,
  0xa9119b60369ffebdULL,0x1fff7ac80904bf45ULL,0xac12fb171817eee7ULL,0xaf08da9177dda93dULL,
  0x1b0cab936e65c744ULL,0xb559eb1d04e5e932ULL,0xc37b45b3f8d6f2baULL,0xc3a9dc228caac9e9ULL,
  0xf3b8b6675a6507ffULL,0x9fc477de4ed681daULL,0x67378d8eccef96cbULL,0x6dd856d94d259236ULL,
  0xa319ce15b0b4db31ULL,0x073973751f12dd5eULL,0x8a8e849eb32781a5ULL,0xe1925c71285279f5ULL,
  0x74c04bf1790c0efeULL,0x4dda48153c94938aULL,0x9d266d6a1cc0542cULL,0x7440fb816508c4feULL,
  0x13328503df48229fULL,0xd6bf7baee43cac40ULL,0x4838d65f6ef6748fULL,0x1e152328f3318deaULL,
  0x8f8419a348f296bfULL,0x72c8834a5957b511ULL,0xd7a023a73260b45cULL,0x94ebc8abcfb56daeULL,
  0x9fc10d0f989993e0ULL,0xde68a2355b93cae6ULL,0xa44cfe79ae538bbeULL,0x9d1d84fcce371425ULL,
  0x51d2b1ab2ddfb636ULL,0x2fd7e4b9e72cd38cULL,0x65ca5b96b7552210ULL,0xdd69a0d8ab3b546dULL,
  0x604d51b25fbf70e2ULL,0x73aa8a564fb7ac9eULL,0x1a8c1e992b941148ULL,0xaac40a2703d9bea0ULL,
  0x764dbeae7fa4f3a6ULL,0x1e99b96e70a9be8bULL,0x2c5e9deb57ef4743ULL,0x3a938fee32d29981ULL,
  0x26e6db8ffdf5adfeULL,0x469356c504ec9f9dULL,0xc8763c5b08d1908cULL,0x3f6c6af859d80055ULL,
  0x7f7cc39420a3a545ULL,0x9bfb227ebdf4c5ceULL,0x89039d79d6fc5c5cULL,0x8fe88b57305e2ab6ULL,
  0xa09e8c8c35ab96deULL,0xfa7e393983325753ULL,0xd6b6d0ecc617c699ULL,0xdfea21ea9e7557e3ULL,
  0xb67c1fa481680af8ULL,0xca1e3785a9e724e5ULL,0x1cfc8bed0d681639ULL,0xd18d8549d140caeaULL,
  0x4ed0fe7e9dc91335ULL,0xe4dbf0634473f5d2ULL,0x1761f93a44d5aefeULL,0x53898e4c3910da55ULL,
  0x734de8181f6ec39aULL,0x2680b122baa28d97ULL,0x298af231c85bafabULL,0x7983eed3740847d5ULL,
  0x66c1a2a1a60cd889ULL,0x9e17e49642a3e4c1ULL,0xedb454e7badc0805ULL,0x50b704cab602c329ULL,
  0x4cc317fb9cddd023ULL,0x66b4835d9eafea22ULL,0x219b97e26ffc81bdULL,0x261e4e4c0a333a9dULL,
  0x1fe2cca76517db90ULL,0xd7504dfa8816edbbULL,0xb9571fa04dc089c8ULL,0x1ddc0325259b27deULL,
  0xcf3f4688801eb9aaULL,0xf4f5d05c10cab243ULL,0x38b6525c21a42b0eULL,0x36f60e2ba4fa6800ULL,
  0xeb3593803173e0ceULL,0x9c4cd6257c5a3603ULL,0xaf0c317d32adaa8aULL,0x258e5a80c7204c4bULL,
  0x8b889d624d44885dULL,0xf4d14597e660f855ULL,0xd4347f66ec8941c3ULL,0xe699ed85b0dfb40dULL,
  0x2472f6207c2d0484ULL,0xc2a1e7b5b459aeb5ULL,0xab4f6451cc1d45ecULL,0x63767572ae3d6174ULL,
  0xa59e0bd101731a28ULL,0x116d0016cb948f09ULL,0x2cf9c8ca052f6e9fULL,0x0b090a7560a968e3ULL,
  0xabeeddb2dde06ff1ULL,0x58efc10b06a2068dULL,0xc6e57a78fbd986e0ULL,0x2eab8ca63ce802d7ULL,
  0x14a195640116f336ULL,0x7c0828dd624ec390ULL,0xd74bbe77e6116ac7ULL,0x804456af10f5fb53ULL,
  0xebe9ea2adf4321c7ULL,0x03219a39ee587a30ULL,0x49787fef17af9924ULL,0xa1e9300cd8520548ULL,
  0x5b45e522e4b1b4efULL,0xb49c3b3995091a36ULL,0xd4490ad526f14431ULL,0x12a8f216af9418c2ULL,
  0x001f837cc7350524ULL,0x1877b51e57a764d5ULL,0xa2853b80f17f58eeULL,0x993e1de72d36d310ULL,
  0xb3598080ce64a656ULL,0x252f59cf0d9f04bbULL,0xd23c8e176d113600ULL,0x1bda0492e7e4586eULL,
  0x21e0bd5026c619bfULL,0x3b097adaf088f94eULL,0x8d14dedb30be846eULL,0xf95cffa23af5f6f4ULL,
  0x3871700761b3f743ULL,0xca672b91e9e4fa16ULL,0x64c8e531bff53b55ULL,0x241260ed4ad1e87dULL,
  0x106c09b972d2e822ULL,0x7fba195410e5ca30ULL,0x7884d9bc6cb569d8ULL,0x0647dfedcd894a29ULL,
  0x63573ff03e224774ULL,0x4fc8e9560f91b123ULL,0x1db956e450275779ULL,0xb8d91274b9e9d4fbULL,
  0xa2ebee47e2fbfce1ULL,0xd9f1f30ccd97fb09ULL,0xefed53d75fd64e6bULL,0x2e6d02c36017f67fULL,
  0xa9aa4d20db084e9bULL,0xb64be8d8b25396c1ULL,0x70cb6af7c2d5bcf0ULL,0x98f076a4f7a2322eULL,
  0xbf84470805e69b5fULL,0x94c3251f06f90cf3ULL,0x3e003e616a6591e9ULL,0xb925a6cd0421aff3ULL,
  0x61bdd1307c66e300ULL,0xbf8d5108e27e0d48ULL,0x240ab57a8b888b20ULL,0xfc87614baf287e07ULL,
  0xef02cdd06ffdb432ULL,0xa1082c0466df6c0aULL,0x8215e577001332c8ULL,0xd39bb9c3a48db6cfULL,
  0x2738259634305c14ULL,0x61cf4f94c97df93dULL,0x1b6baca2ae4e125bULL,0x758f450c88572e0bULL,
  0x959f587d507a8359ULL,0xb063e962e045f54dULL,0x60e8ed72c0dff5d1ULL,0x7b64978555326f9fULL,
  0xfd080d236da814baULL,0x8c90fd9b083f4558ULL,0x106f72fe81e2c590ULL,0x7976033a39f7d952ULL,
  0xa4ec0132764ca04bULL,0x733ea705fae4fa77ULL,0xb4d8f77bc3e56167ULL,0x9e21f4f903b33fd9ULL,
  0x9d765e419fb69f6dULL,0xd30c088ba61ea5efULL,0x5d94337fbfaf7f5bULL,0x1a4e4822eb4d7a59ULL,
  0x6ffe73e81b637fb3ULL,0xddf957bc36d8b9caULL,0x64d0e29eea8838b3ULL,0x08dd9bdfd96b9f63ULL,
  0x087e79e5a57d1d13ULL,0xe328e230e3e2b3fbULL,0x1c2559e30f0946beULL,0x720bf5f26f4d2eaaULL,
  0xb0774d261cc609dbULL,0x443f64ec5a371195ULL,0x4112cf68649a260eULL,0xd813f2fab7f5c5caULL,
  0x660d3257380841eeULL,0x59ac2c7873f910a3ULL,0xe846963877671a17ULL,0x93b633abfa3469f8ULL,
  0xc0c0f5a60ef4cdcfULL,0xcaf21ecd4377b28cULL,0x57277707199b8175ULL,0x506c11b9d90e8b1dULL,
  0xd83cc2687a19255fULL,0x4a29c6465a314cd1ULL,0xed2df21216235097ULL,0xb5635c95ff7296e2ULL,
  0x22af003ab672e811ULL,0x52e762596bf68235ULL,0x9aeba33ac6ecc6b0ULL,0x944f6de09134dfb6ULL,
  0x6c47bec883a7de39ULL,0x6ad047c430a12104ULL,0xa5b1cfdba0ab4067ULL,0x7c45d833aff07862ULL,
  0x5092ef950a16da0bULL,0x9338e69c052b8e7bULL,0x455a4b4cfe30e3f5ULL,0x6b02e63195ad0cf8ULL,
  0x6b17b224bad6bf27ULL,0xd1e0ccd25bb9c169ULL,0xde0c89a556b9ae70ULL,0x50065e535a213cf6ULL,
  0x9c1169fa2777b874ULL,0x78edefd694af1eedULL,0x6dc93d9526a50e68ULL,0xee97f453f06791edULL,
  0x32ab0edb696703d3ULL,0x3a6853c7e70757a7ULL,0x31865ced6120f37dULL,0x67fef95d92607890ULL,
  0x1f2b1d1f15f6dc9cULL,0xb69e38a8965c6b65ULL,0xaa9119ff184cccf4ULL,0xf43c732873f24c13ULL,
  0xfb4a3d794a9a80d2ULL,0x3550c2321fd6109cULL,0x371f77e76bb8417eULL,0x6bfa9aae5ec05779ULL,
  0xcd04f3ff001a4778ULL,0xe3273522064480caULL,0x9f91508bffcfc14aULL,0x049a7f41061a9e60ULL,
  0xfcb6be43a9f2fe9bULL,0x08de8a1c7797da9bULL,0x8f9887e6078735a1ULL,0xb5b4071dbfc73a66ULL,
  0x230e343dfba08d33ULL,0x43ed7f5a0fae657dULL,0x3a88a0fbbcb05c63ULL,0x21874b8b4d2dbc4fULL,
  0x1bdea12e35f6a8c9ULL,0x53c065c6c8e63528ULL,0xe34a1d250e7a8d6bULL,0xd6b04d3b7651dd7eULL,
  0x5e90277e7cb39e2dULL,0x2c046f22062dc67dULL,0xb10bb459132d0a26ULL,0x3fa9ddfb67e2f199ULL,
  0x0e09b88e1914f7afULL,0x10e8b35af3eeab37ULL,0x9eedeca8e272b933ULL,0xd4c718bc4ae8ae5fULL,
  0x81536d601170fc20ULL,0x91b534f885818a06ULL,0xec8177f83f900978ULL,0x190e714fada5156eULL,
  0xb592bf39b0364963ULL,0x89c350c893ae7dc1ULL,0xac042e70f8b383f2ULL,0xb49b52e587a1ee60ULL,
  0xfb152fe3ff26da89ULL,0x3e666e6f69ae2c15ULL,0x3b544ebe544c19f9ULL,0xe805a1e290cf2456ULL,
  0x24b33c9d7ed25117ULL,0xe74733427b72f0c1ULL,0x0a804d18b7097475ULL,0x57e3306d881edb4fULL,
  0x4ae7d6a36eb5dbcbULL,0x2d8d5432157064c8ULL,0xd1e649de1e7f268bULL,0x8a328a1cedfe552cULL,
  0x07a3aec79624c7daULL,0x84547ddc3e203c94ULL,0x990a98fd5071d263ULL,0x1a4ff12616eefc89ULL,
  0xf6f7fd1431714200ULL,0x30c05b1ba332f41cULL,0x8d2636b81555a786ULL,0x46c9feb55d120902ULL,
  0xccec0a73b49c9921ULL,0x4e9d2827355fc492ULL,0x19ebb029435dcb0fULL,0x4659d2b743848a2cULL,
  0x963ef2c96b33be31ULL,0x74f85198b05a2e7dULL,0x5a0f544dd2b1fb18ULL,0x03727073c2e134b1ULL,
  0xc7f6aa2de59aea61ULL,0x352787baa0d7c22fULL,0x9853eab63b5e0b35ULL,0xabbdcdd7ed5c0860ULL,
  0xcf05daf5ac8d77b0ULL,0x49cad48cebf4a71eULL,0x7a4c10ec2158c4a6ULL,0xd9e92aa246bf719eULL,
  0x13ae978d09fe5557ULL,0x730499af921549ffULL,0x4e4b705b92903ba4ULL,0xff577222c14f0a3aULL,
  0x55b6344cf97aafaeULL,0xb862225b055b6960ULL,0xcac09afbddd2cdb4ULL,0xdaf8e9829fe96b5fULL,
  0xb5fdfc5d3132c498ULL,0x310cb380db6f7503ULL,0xe87fbb46217a360eULL,0x2102ae466ebb1148ULL,
  0xf8549e1a3aa5e00dULL,0x07a69afdcc42261aULL,0xc4c118bfe78feaaeULL,0xf9f4892ed96bd438ULL,
  0x1af3dbe25d8f45daULL,0xf5b4b0b0d2deeeb4ULL,0x962aceefa82e1c84ULL,0x046e3ecaaf453ce9ULL,
  0xf05d129681949a4cULL,0x964781ce734b3c84ULL,0x9c2ed44081ce5fbdULL,0x522e23f3925e319eULL,
  0x177e00f9fc32f791ULL,0x2bc60a63a6f3b3f2ULL,0x222bbfae61725606ULL,0x486289ddcc3d6780ULL,
  0x7dc7785b8efdfc80ULL,0x8af38731c02ba980ULL,0x1fab64ea29a2ddf7ULL,0xe4d9429322cd065aULL,
  0x9da058c67844f20cULL,0x24c0e332b70019b0ULL,0x233003b5a6cfe6adULL,0xd586bd01c5c217f6ULL,
  0x5e5637885f29bc2bULL,0x7eba726d8c94094bULL,0x0a56a5f0bfe39272ULL,0xd79476a84ee20d06ULL,
  0x9e4c1269baa4bf37ULL,0x17efee45b0dee640ULL,0x1d95b0a5fcf90bc6ULL,0x93cbe0b699c2585dULL,
  0x65fa4f227a2b6d79ULL,0xd5f9e858292504d5ULL,0xc2b5a03f71471a6fULL,0x59300222b4561e00ULL,
  0xce2f8642ca0712dcULL,0x7ca9723fbb2e8988ULL,0x2785338347f2ba08ULL,0xc61bb3a141e50e8cULL,
  0x150f361dab9dec26ULL,0x9f6a419d382595f4ULL,0x64a53dc924fe7ac9ULL,0x142de49fff7a7c3dULL,
  0x0c335248857fa9e7ULL,0x0a9c32d5eae45305ULL,0xe6c42178c4bbb92eULL,0x71f1ce2490d20b07ULL,
  0xf1bcc3d275afe51aULL,0xe728e8c83c334074ULL,0x96fbf83a12884624ULL,0x81a1549fd6573da5ULL,
  0x5fa7867caf35e149ULL,0x56986e2ef3ed091bULL,0x917f1dd5f8886c61ULL,0xd20d8c88c8ffe65fULL,
  0x31d71dce64b2c310ULL,0xf165b587df898190ULL,0xa57e6339dd2cf3a0ULL,0x1ef6e6dbb1961ec9ULL,
  0x70cc73d90bc26e24ULL,0xe21a6b35df0c3ad7ULL,0x003a93d8b2806962ULL,0x1c99ded33cb890a1ULL,
  0xcf3145de0add4289ULL,0xd0e4427a5514fb72ULL,0x77c621cc9fb3a483ULL,0x67a34dac4356550bULL,
  0xf8d626aaaf278509ULL
};

static U64 poly_key(const Pos*p){
  U64 k=0;
  for(int sq=0;sq<64;sq++){ int pc=p->board[sq]; if(pc==EMPTY) continue;
    k^=poly_rnd[64*(2*(pc%6)+(pc/6==WHITE?1:0))+sq]; }
  if(p->castle&1) k^=poly_rnd[768]; if(p->castle&2) k^=poly_rnd[769];
  if(p->castle&4) k^=poly_rnd[770]; if(p->castle&8) k^=poly_rnd[771];
  if(p->ep<64&&(pawn_att[p->side^1][p->ep]&p->pieces[p->side][PAWN])) k^=poly_rnd[772+(p->ep&7)];
  if(p->side==WHITE) k^=poly_rnd[780];
  return k; }
static FILE *book_f;
static const unsigned char *book_data;
static long book_n;
static int opt_ownbook=0,opt_bookbest=0,opt_bookply=30;
#ifdef CE_EMBEDDED
#define BOOK_DEFAULT "embedded"
#else
#define BOOK_DEFAULT "Perfect2023.bin"
#endif
static char opt_bookfile[600]=BOOK_DEFAULT,book_status[2200]="info string Book: not loaded";
static void book_close(void){ if(book_f){ fclose(book_f); book_f=NULL; } book_data=NULL; book_n=0; }
static int book_open(const char*file){
  book_close();
#ifdef CE_EMBEDDED
  if(file&&!strcmp(file,"embedded")){
    size_t sz=blob_size(ce_book_start,ce_book_end);
    if(sz>=16&&sz%16==0&&sz/16<=2147483647UL){
      book_data=ce_book_start; book_n=(long)(sz/16);
      snprintf(book_status,sizeof book_status,"info string Book: embedded Perfect2023.bin (%ld entries)",book_n);
      return 1;
    }
    snprintf(book_status,sizeof book_status,"info string Book: invalid embedded Perfect2023.bin");
    return 0;
  }
#endif
  if(!file||!file[0]){ snprintf(book_status,sizeof book_status,"info string Book: no file set"); return 0; }
  for(int i=0;i<4;i++){
    char path[1700];
    if(i==0) snprintf(path,sizeof path,"%s",file);
    else if(i==1) snprintf(path,sizeof path,"%s%s",exe_dir,file);
    else if(i==2) snprintf(path,sizeof path,"%sbooks/%s",exe_dir,file);
    else snprintf(path,sizeof path,"books/%s",file);
    if((i==1||i==2)&&!exe_dir[0]) continue;
    FILE*f=fopen(path,"rb"); if(!f) continue;
    long sz=-1; if(fseek(f,0,SEEK_END)==0) sz=ftell(f);
    if(sz>=16){ book_f=f; book_n=sz/16;
      snprintf(book_status,sizeof book_status,"info string Book: %s (%ld entries%s)",path,book_n,sz%16?", trailing bytes ignored":"");
      return 1; }
    fclose(f);
    snprintf(book_status,sizeof book_status,"info string Book: %s is empty or not a Polyglot book",path); return 0; }
  snprintf(book_status,sizeof book_status,"info string Book: %s not found (looked in the working directory, next to the executable and in books/)",file);
  return 0; }
static int book_read(long i,U64*key,uint16_t*mv,uint16_t*w){
  unsigned char b[16];
  if(i<0||i>=book_n) return 0;
  if(book_data) memcpy(b,book_data+(size_t)i*16,16);
  else if(!book_f||fseek(book_f,i*16L,SEEK_SET)||fread(b,1,16,book_f)!=16) return 0;
  U64 k=0; for(int j=0;j<8;j++) k=(k<<8)|b[j];
  *key=k; *mv=(uint16_t)((b[8]<<8)|b[9]); *w=(uint16_t)((b[10]<<8)|b[11]); return 1; }

static void poly_move_str(const Pos*p,uint16_t m,char*out){
  int tf=m&7,tr=(m>>3)&7,ff=(m>>6)&7,fr=(m>>9)&7,pr=(m>>12)&7;
  int from=fr*8+ff,to=tr*8+tf,pc=p->board[from];
  if(pc!=EMPTY&&pc%6==KING&&p->board[to]!=EMPTY&&p->board[to]/6==pc/6&&p->board[to]%6==ROOK) to=to>from?from+2:from-2;
  out[0]=(char)('a'+(from&7)); out[1]=(char)('1'+(from>>3)); out[2]=(char)('a'+(to&7)); out[3]=(char)('1'+(to>>3));
  out[4]=0; if(pr>=1&&pr<=4){ out[4]="nbrq"[pr-1]; out[5]=0; } }
static U64 book_rng=0x9E3779B97F4A7C15ULL;
static Move book_probe(Pos*p,int*wout,int*wtot){
  if(book_n<=0) return 0;
  U64 key=poly_key(p);
  long lo=0,hi=book_n;
  while(lo<hi){ long mid=lo+(hi-lo)/2; U64 k; uint16_t m,w; if(!book_read(mid,&k,&m,&w)) return 0; if(k<key) lo=mid+1; else hi=mid; }
  Move cand[64]; int wt[64],nc=0; long total=0;
  for(long i=lo;i<book_n&&nc<64;i++){
    U64 k; uint16_t m,w; if(!book_read(i,&k,&m,&w)||k!=key) break;
    char str[8]; poly_move_str(p,m,str); Move mv=parse_move(p,str); if(!mv) continue;
    int dup=-1; for(int j=0;j<nc;j++) if(cand[j]==mv) dup=j;
    if(dup>=0) wt[dup]+=w; else { cand[nc]=mv; wt[nc]=w; nc++; }
    total+=w; }
  if(!nc) return 0;
  int pick=0;
  if(opt_bookbest){ for(int j=1;j<nc;j++) if(wt[j]>wt[pick]) pick=j; }
  else if(total>0){
    book_rng^=book_rng<<13; book_rng^=book_rng>>7; book_rng^=book_rng<<17;
    long r=(long)((book_rng>>11)%(U64)total), acc=0;
    for(pick=0;pick<nc;pick++){ acc+=wt[pick]; if(r<acc) break; }
    if(pick>=nc) pick=nc-1; }
  else { book_rng^=book_rng<<13; book_rng^=book_rng>>7; book_rng^=book_rng<<17; pick=(int)((book_rng>>11)%(U64)nc); }
  if(wout) *wout=wt[pick]; if(wtot) *wtot=(int)total;
  return cand[pick]; }

static int64_t now_ns(void){
#ifdef _WIN32
  LARGE_INTEGER f,c; QueryPerformanceFrequency(&f); QueryPerformanceCounter(&c);
  return (int64_t)(c.QuadPart/f.QuadPart)*1000000000LL+(int64_t)((c.QuadPart%f.QuadPart)*1000000000LL/f.QuadPart);
#else
  struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return (int64_t)ts.tv_sec*1000000000LL+ts.tv_nsec;
#endif
}

static U64 nt_nodes,nt_checked,nt_bad,nt_hash;
static void nnuetest_rec(Pos*p,int d){
  if(d==0) return;
  MoveList ml; gen_moves(p,&ml,GEN_ALL);
  for(int i=0;i<ml.count;i++){
    Undo u; if(!make_move(p,ml.moves[i],&u)) continue;
    nt_nodes++;
    if(d==1||((p->key>>17)%3)==0){
      int a=sf_eval(p),b=sf_eval_scratch(p); nt_checked++; nt_hash=nt_hash*1000003ULL+(U64)(a+20000);
      if(a!=b){ if(nt_bad<5){ char mv[8]; move_str(ml.moves[i],mv); printf("MISMATCH after %s: incremental=%d scratch=%d\n",mv,a,b); } nt_bad++; } }
    nnuetest_rec(p,d-1); unmake_move(p,&u); }
}
static int nnuetest(Pos*p,int d){
  if(!sf_loaded){ printf("nnuetest: no Solar Flare net loaded\n"); return 0; }
  if(!sf_acc_ok) printf("note: weights too large for int16 accumulators, the exact slow path is in use (kernels not exercised)\n");
  int save=simd_level,fail=0; U64 ref=0;
  acc_rebase(p);
  for(int lv=0;lv<=simd_max;lv++){
    simd_set(lv); nt_nodes=nt_checked=nt_bad=0; nt_hash=1469598103934665603ULL;
    nnuetest_rec(p,d);
    printf("nnuetest simd=%-7s depth=%d nodes=%llu evals=%llu mismatches=%llu checksum=%016llx\n",simd_name[lv],d,
      (unsigned long long)nt_nodes,(unsigned long long)nt_checked,(unsigned long long)nt_bad,(unsigned long long)nt_hash);
    if(nt_bad) fail=1; if(lv==0) ref=nt_hash; else if(nt_hash!=ref) fail=1; }
  simd_set(save);
  printf(fail?"nnuetest: FAILED\n":"nnuetest: OK\n"); return !fail;
}
static void nnubench(Pos*p){
  if(!sf_loaded||!sf_acc_ok){ printf("nnubench: needs a loaded net with int16-safe weights\n"); return; }
  acc_rebase(p); AccEntry a=p->accs[0],b=a; volatile int64_t sink=0; int save=simd_level; const int N=2000000;
  for(int lv=0;lv<=simd_max;lv++){
    simd_set(lv);
    AccEntry *src=&a,*dst=&b;
    int64_t t0=now_ns();
    for(int i=0;i<N;i++){ int sq=(i*7)&63,pc=i&5;
      for(int g=0;g<2;g++) acc_upd(dst->v[g],src->v[g],sf_row(g,pc,sq),NULL,sf_row(g,pc,(sq+9)&63),NULL);
      AccEntry*t=src; src=dst; dst=t; sink+=src->v[0][i&127]; }
    int64_t t1=now_ns();
    for(int i=0;i<N;i++) sink+=acc_out(a.v[0],a.v[1])+i;
    int64_t t2=now_ns();
    for(int i=0;i<N/20;i++){ acc_refresh_root(p); sink+=p->accs[0].v[0][i&127]; }
    int64_t t3=now_ns();
    printf("nnubench simd=%-7s  move update (both perspectives): %6.1f ns | output layer: %6.1f ns | full refresh: %7.1f ns\n",
      simd_name[lv],(double)(t1-t0)/N,(double)(t2-t1)/N,(double)(t3-t2)/(N/20)); }
  simd_set(save);
}
static void reset_search_state(void){
  tt_clear(); memset(phash,0,sizeof phash);
  memset(history,0,sizeof history); memset(contHist,0,sizeof contHist); memset(contHist2,0,sizeof contHist2); memset(capHist,0,sizeof capHist);
  memset(counter,0,sizeof counter); }
static int next_int(char **cursor){ char*t=next_token(cursor); return t?atoi(t):0; }
static const char*bench_fens[]={
 "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",
 "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
 "r2q1rk1/pp2ppbp/2np1np1/2p5/2B1P1b1/2NP1N2/PPP2PPP/R1BQ1RK1 w - - 0 10",
 "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1",
 "2rr3k/pp3pp1/1nnqbN1p/3pN3/2pP4/2P3Q1/PPB4P/R4RK1 w - - 0 1"};

int main(int argc, char *argv[]) {
  (void)argc;
  setvbuf(stdout,NULL,_IONBF,0);
  setvbuf(stdin,NULL,_IONBF,0);
  find_exe_dir(argv[0]); fd_load(); neural_init(); simd_detect(); init_tables(); book_open(opt_bookfile); tt_alloc(64); set_startpos(&pos); rep_n=0; rep_hist[rep_n++]=pos.key;

  char line[8192];
  for(;;){
    if(pending[0]){ strncpy(line,pending,sizeof line-1); line[sizeof line-1]=0; pending[0]=0; }
    else if(!fgets(line,sizeof line,stdin)) break;
    char *cursor=line;
    char*cmd=next_token(&cursor); if(!cmd) continue;
    if(!strcmp(cmd,"uci")){
      printf("id name Crimson Engine 1.0\nid author Transfinited >w<\n");
      printf("option name Hash type spin default 64 min 1 max 4096\n");
      printf("option name MoveOverhead type spin default 30 min 0 max 1000\n");
      printf("option name Pruning type check default true\n");
      printf("option name SEE type check default true\n");
      printf("option name ContHist type check default true\n");
      printf("option name FinalDestination type check default false\n");
      printf("info string FD weights %s%s\n",fd_loaded?"loaded from ":"",fd_source);
      printf("option name SolarFlare type check default true\n");
      printf("option name SIMD type combo default auto var auto var avx512 var avx2 var scalar\n");
      printf("option name SearchTweaks type check default true\n");
      printf("option name OwnBook type check default false\n");
      printf("option name BookFile type string default %s\n",BOOK_DEFAULT);
      printf("option name BookBestMove type check default false\n");
      printf("option name BookMaxPly type spin default 30 min 0 max 200\n");
      printf("%s\n",sf_status);
      printf("%s\n",book_status);
      printf("info string SIMD: using %s (CPU supports up to %s)%s\n",simd_name[simd_level],simd_name[simd_max],
        (sf_loaded&&sf_acc_ok&&!sf_out_ok)?"; output weights are large, output layer runs scalar":"");
      printf("uciok\n"); }
    else if(!strcmp(cmd,"isready")) printf("readyok\n");
    else if(!strcmp(cmd,"ucinewgame")){ fd_n=0; reset_search_state(); set_startpos(&pos); rep_n=0; rep_hist[rep_n++]=pos.key; }
    else if(!strcmp(cmd,"setoption")){
      char name[128]="",val[600]=""; char*t; int mode=0;
      while((t=next_token(&cursor))){
        if(mode==0&&!strcmp(t,"name")){ mode=1; continue; }
        if(mode==1&&!strcmp(t,"value")){ mode=2; continue; }
        char*dst=mode==2?val:name; size_t cap=mode==2?sizeof val:sizeof name;
        if(mode==0) continue;
        size_t l=strlen(dst); if(l&&l+1<cap){ dst[l++]=' '; dst[l]=0; }
        strncat(dst,t,cap-strlen(dst)-1); }
      int v=(!strcmp(val,"true")||atoi(val)>0);
      if(!strcmp(name,"Hash")){ int mb=atoi(val); if(mb>0){ if(mb>4096) mb=4096; tt_alloc(mb); } }
      else if(!strcmp(name,"MoveOverhead")){ int ov=atoi(val); opt_overhead=ov<0?0:(ov>1000?1000:ov); }
      else if(!strcmp(name,"Pruning")) opt_prune=v;
      else if(!strcmp(name,"SEE")) opt_see=v;
      else if(!strcmp(name,"ContHist")) opt_cont=v;
      else if(!strcmp(name,"FinalDestination")){opt_fd=v;tt_clear();}
      else if(!strcmp(name,"SolarFlare")){opt_sf=v;tt_clear();}
      else if(!strcmp(name,"SearchTweaks")) opt_tweaks=v;
      else if(!strcmp(name,"OwnBook")){ opt_ownbook=v; if(v&&book_n<=0) book_open(opt_bookfile); printf("%s\n",book_status); }
      else if(!strcmp(name,"BookFile")){ snprintf(opt_bookfile,sizeof opt_bookfile,"%s",val); book_open(opt_bookfile); printf("%s\n",book_status); }
      else if(!strcmp(name,"BookBestMove")) opt_bookbest=v;
      else if(!strcmp(name,"BookMaxPly")){ int b=atoi(val); opt_bookply=b<0?0:(b>200?200:b); }
      else if(!strcmp(name,"SIMD")){ int lv=!strcmp(val,"scalar")?0:!strcmp(val,"avx2")?1:!strcmp(val,"avx512")?2:simd_auto;
        simd_set(lv); printf("info string SIMD: using %s\n",simd_name[simd_level]); } }
    else if(!strcmp(cmd,"position")){
      char *t=next_token(&cursor);
      Pos next; int have_position=0;
      if(t&&!strcmp(t,"startpos")){
        set_startpos(&next); have_position=1;
        t=next_token(&cursor);
      }else if(t&&!strcmp(t,"fen")){
        char fen[512]=""; size_t used=0; int fen_overflow=0;
        while((t=next_token(&cursor))&&strcmp(t,"moves")){
          size_t n=strlen(t);
          if(used+n+2>=sizeof fen){ fen_overflow=1; break; }
          if(used) fen[used++]=' ';
          memcpy(fen+used,t,n); used+=n; fen[used]=0;
        }
        if(!fen_overflow&&used&&parse_fen(&next,fen)) have_position=1;
      }
      if(!have_position){
        printf("info string invalid position command; keeping previous position\n");
        continue;
      }

      FDFrame new_fd[8]; int new_fd_n=0; fd_push(new_fd,&new_fd_n,&next);
      U64 new_hist[REP_MAX]; int new_rep_n=0;
      new_hist[new_rep_n++]=next.key;
      int bad_move=0;
      if(t&&!strcmp(t,"moves")){
        while((t=next_token(&cursor))!=NULL){
          Move m=parse_move(&next,t);
          if(!m){
            printf("info string invalid move in position: %s; keeping previous position\n",t);
            bad_move=1; break;
          }
          Undo u;
          if(!make_move(&next,m,&u)){
            printf("info string illegal move in position: %s; keeping previous position\n",t);
            bad_move=1; break;
          }
          acc_rebase(&next); fd_push(new_fd,&new_fd_n,&next);
          if(new_rep_n<REP_KEEP) new_hist[new_rep_n++]=next.key;
          else{
            memmove(new_hist,new_hist+1,(REP_KEEP-1)*sizeof(U64));
            new_hist[REP_KEEP-1]=next.key;
          }
        }
      }
      if(!bad_move){
        pos=next; rep_n=new_rep_n; fd_n=new_fd_n; memcpy(fd_hist,new_fd,fd_n*sizeof(FDFrame));
        memcpy(rep_hist,new_hist,(size_t)rep_n*sizeof(U64));
      }
    }
    else if(!strcmp(cmd,"go")){
      int depth=MAX_PLY-2,movetime=0,infinite=0,movestogo=0;
      long long wtime=0,btime=0,winc=0,binc=0,nl=0; int have_w=0,have_b=0; char*t;
      while((t=next_token(&cursor))){
        if(!strcmp(t,"depth")) depth=next_int(&cursor);
        else if(!strcmp(t,"movetime")) movetime=next_int(&cursor);
        else if(!strcmp(t,"wtime")){ t=next_token(&cursor); if(t){ wtime=atoll(t); have_w=1; } }
        else if(!strcmp(t,"btime")){ t=next_token(&cursor); if(t){ btime=atoll(t); have_b=1; } }
        else if(!strcmp(t,"winc")){ t=next_token(&cursor); winc=t?atoll(t):0; }
        else if(!strcmp(t,"binc")){ t=next_token(&cursor); binc=t?atoll(t):0; }
        else if(!strcmp(t,"movestogo")) movestogo=next_int(&cursor);
        else if(!strcmp(t,"nodes")){ t=next_token(&cursor); nl=t?atoll(t):0; }
        else if(!strcmp(t,"infinite")||!strcmp(t,"ponder")) infinite=1; }
      nodes_limit=(U64)nl;
      int use_time=0; int64_t soft=0,hard=0;
      if(movetime>0){ use_time=1; soft=hard=movetime>opt_overhead?movetime-opt_overhead:1; }
      else if(!infinite){
        int64_t my=pos.side==WHITE?wtime:btime,inc=pos.side==WHITE?winc:binc;
        int have_clock=pos.side==WHITE?have_w:have_b;
        if(inc<0) inc=0;
        if(have_clock){ my-=opt_overhead; if(my<1) my=1;
          int mtg=movestogo>0?movestogo:28;
          int64_t base=my/mtg+inc*3/4; if(base>my*4/5) base=my*4/5; if(base<1) base=1;
          soft=base; hard=MIN(base*5,my*3/5); if(hard<soft) hard=soft; if(hard<1) hard=1; use_time=1; } }
      Move m=0; int from_book=0;
      if(opt_ownbook&&!infinite&&book_n>0){
        int bply=(pos.full-1)*2+(pos.side==BLACK?1:0), bw=0, bt=0;
        if(bply<opt_bookply){ m=book_probe(&pos,&bw,&bt);
          if(m){ from_book=1; char bs[8]; move_str(m,bs); printf("info string book move %s (weight %d of %d)\n",bs,bw,bt); } } }
      if(!from_book) m=think(&pos,depth,soft,hard,use_time,1);
      char b[8]; move_str(m,b); printf("bestmove %s\n",m?b:"0000");
      if(quit_flag) break; }
    else if(!strcmp(cmd,"stop")) stop_search=1;
    else if(!strcmp(cmd,"quit")) break;
    else if(!strcmp(cmd,"d")){ print_board(&pos); printf("key %016llx polykey %016llx eval %d\n",(unsigned long long)pos.key,(unsigned long long)poly_key(&pos),evaluate(&pos)); }
    else if(!strcmp(cmd,"eval")) printf("eval = %d\n",evaluate(&pos));
    else if(!strcmp(cmd,"perft")){ int d=next_int(&cursor); if(d<1) d=1; if(d>100) d=100; acc_rebase(&pos);
      int64_t t0=now_ms(); U64 n=perft(&pos,d); int64_t ms=now_ms()-t0; if(ms<1) ms=1;
      printf("perft(%d) = %llu, %lld ms, %llu nps\n",d,(unsigned long long)n,(long long)ms,
        (unsigned long long)(n*1000ULL/(U64)ms)); }
    else if(!strcmp(cmd,"bench")){
      U64 tot=0; int64_t t0=now_ms(); poll_input=0;
      for(int i=0;i<5;i++){ reset_search_state(); parse_fen(&pos,bench_fens[i]); rep_n=0; rep_hist[rep_n++]=pos.key;
        think(&pos,11,0,0,0,0); tot+=nodes; }
      poll_input=1;
      int64_t ms=now_ms()-t0; if(ms<1) ms=1;
      printf("bench: %llu nodes %lld ms %llu nps\n",(unsigned long long)tot,(long long)ms,
        (unsigned long long)(tot*1000ULL/(U64)ms));
      set_startpos(&pos); rep_n=0; rep_hist[rep_n++]=pos.key; }
    else if(!strcmp(cmd,"nnuetest")){ int d=next_int(&cursor); if(d<1) d=3; if(d>6) d=6; nnuetest(&pos,d); }
    else if(!strcmp(cmd,"nnubench")) nnubench(&pos);
    else if(!strcmp(cmd,"play")){ char*t=next_token(&cursor);
      poll_input=0; play_mode(&pos,(t&&t[0]=='b')?BLACK:WHITE); poll_input=1; }
  }
  book_close(); free(tt); return 0;
}
