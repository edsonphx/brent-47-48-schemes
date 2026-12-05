// Independent normalized jet reconstruction. Input: eleven i32le seed rows,
// original marked point followed by ten selected tangent rows. No higher
// coefficient or archived verifier is an input. Output: i32le degree files.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
#include <omp.h>
using namespace std;
constexpr int D=2304,E=4096,NR=2153,NP=48*256;
constexpr int64_t PRIME=998244353;
using Entry=pair<int,int>;
void need(bool b,const char*m){if(!b){cerr<<m<<"\n";abort();}}
int mod(int64_t x){x%=PRIME;return int(x<0?x+PRIME:x);}
int inverse(int x){int a=x,r=1;for(int64_t n=PRIME-2;n;n>>=1){if(n&1)r=mod(int64_t(r)*a);a=mod(int64_t(a)*a);}need(mod(int64_t(r)*x)==1,"nonunit pivot");return r;}
struct Row {vector<int32_t> v; vector<double> c; int height=0; Row():v(D),c(D){} void finish(){height=0;for(int i=0;i<D;i++){c[i]=v[i];height=max(height,int(abs(int64_t(v[i]))));}}};
struct F3 {array<uint64_t,64>a{},b{};};
struct Op {int lead,scale;vector<Entry> reduce;};
struct Solver {
 vector<vector<Entry>> J;vector<int> vars,eqs;vector<Op> ops;vector<vector<Entry>> back;
 Solver(const Row& point){
  J.resize(D);for(int s=0;s<48;s++)for(int m=0;m<3;m++)for(int j=0;j<16;j++){
   int u=48*s+16*m+j;for(int x=0;x<16;x++)for(int y=0;y<16;y++){
    int a=m==0?j:x,b=m==0?x:(m==1?j:y),c=m==2?j:y;if(m==2){a=x;b=y;}
    int v=(m==0?1:point.v[48*s+a])*(m==1?1:point.v[48*s+16+b])*(m==2?1:point.v[48*s+32+c]);if(v)J[u].push_back({256*a+16*b+c,v});
   }
  }
  vector<int> order(D);iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[&](int a,int b){return J[a].size()!=J[b].size()?J[a].size()<J[b].size():a<b;});
  vector<F3> piv(E);vector<char> has(E);
  for(int i:order){F3 f;for(auto [j,x]:J[i]){int a=(x%3+3)%3;if(a==1)f.a[j/64]|=uint64_t(1)<<(j%64);if(a==2)f.b[j/64]|=uint64_t(1)<<(j%64);}
   while(true){int k=0;while(k<64&&!(f.a[k]|f.b[k]))k++;if(k==64)break;int z=__builtin_ctzll(f.a[k]|f.b[k]),lead=k*64+z;bool one=(f.a[k]>>z)&1;
    if(!has[lead]){if(!one)swap(f.a,f.b);piv[lead]=f;has[lead]=1;vars.push_back(i);eqs.push_back(lead);break;}
    auto &q=piv[lead];for(int j=k;j<64;j++){uint64_t a=f.a[j],b=f.b[j],c=one?q.b[j]:q.a[j],d=one?q.a[j]:q.b[j],az=~(a|b),cz=~(c|d);f.a[j]=(a&cz)|(az&c)|(b&d);f.b[j]=(b&cz)|(az&d)|(a&c);}
   }
  }
  need(vars.size()==NR,"rank != 2153");vector<int> emap(E,-1);for(int i=0;i<NR;i++)emap[eqs[i]]=i;
  vector<map<int,int>> rows(NR),piv2(NR);for(int j=0;j<NR;j++)for(auto [k,v]:J[vars[j]])if(emap[k]>=0)rows[emap[k]][j]=mod(v);
  back.resize(NR);size_t nops=0;
  for(int i=0;i<NR;i++){Op o;auto &r=rows[i];while(!r.empty()){
    int l=r.begin()->first,c=r.begin()->second;if(piv2[l].empty()){
      int f=inverse(c);for(auto &[k,v]:r)v=mod(int64_t(v)*f);piv2[l]=r;o.lead=l;o.scale=f;for(auto [k,v]:r)if(k!=l)back[l].push_back({k,v});ops.push_back(move(o));break;}
    for(auto [k,v]:piv2[l]){auto it=r.find(k);int a=it==r.end()?0:it->second,b=mod(a-int64_t(c)*v);if(b)r[k]=b;else if(it!=r.end())r.erase(it);}o.reduce.push_back({l,c});nops++;
   }need(ops.size()==size_t(i+1),"singular fixed minor");
  }
  size_t nb=0;for(auto&r:back)nb+=r.size();cerr<<"rank "<<vars.size()<<" elimination ops "<<nops<<" back ops "<<nb<<"\n";
 }
 void verify(const Row &r,const double* rhs)const{
  array<int64_t,E> a{};int maxJ=0;for(auto&r:J)for(auto [j,c]:r)maxJ=max(maxJ,abs(c));need((long double)D*r.height*maxJ<9.0e18L,"Jacobian bound");for(int i=0;i<D;i++)if(r.v[i])for(auto [j,c]:J[i])a[j]+=int64_t(r.v[i])*c;
  for(int i=0;i<E;i++)need(isfinite(rhs[i])&&abs(rhs[i])<4503599627370496.0&&rhs[i]==double(int64_t(rhs[i]))&&a[i]+int64_t(rhs[i])==0,"exact tensor coefficient residual mismatch");
 }
 void solve(Row &r,const double* rhs)const{
  array<int,NR> x{};for(int i=0;i<NR;i++){const auto&o=ops[i];int64_t v=mod(-int64_t(rhs[eqs[i]]));for(auto [k,c]:o.reduce)v=mod(v-int64_t(c)*x[k]);x[o.lead]=mod(v*o.scale);}
  for(int i=NR-1;i>=0;i--){int64_t v=x[i];for(auto [k,c]:back[i])v=mod(v-int64_t(c)*x[k]);x[i]=int(v);}
  for(int i=0;i<NR;i++)r.v[vars[i]]=x[i]>PRIME/2?x[i]-PRIME:x[i];r.finish();verify(r,rhs);
 }
};
struct Split{int a,b;};
vector<string> words(int d){vector<string>out;string w;auto rec=[&](auto&& self,int lo)->void{if(int(w.size())==d){out.push_back(w);return;}for(int i=lo;i<10;i++){w.push_back(char('0'+i));self(self,i);w.pop_back();}};if(d==2){for(int i=0;i<10;i++)for(int j=0;j<=i;j++)out.push_back(string{char('0'+j),char('0'+i)});}else rec(rec,0);return out;}
void pair_add(double *p,const Row&a,const Row&b){for(int s=0;s<48;s++){const double*u=a.c.data()+s*48,*v=b.c.data()+s*48+16;for(int i=0;i<16;i++){const double z=u[i];if(z==0)continue;double*q=p+s*256+i*16;
 #pragma omp simd
 for(int j=0;j<16;j++)q[j]+=z*v[j];}}}
void contraction(double *out,const double*p,const Row&c){for(int s=0;s<48;s++){const double*w=c.c.data()+48*s+32,*q=p+256*s;for(int uv=0;uv<256;uv++){double z=q[uv];if(z==0)continue;double*r=out+16*uv;
 #pragma omp simd
 for(int k=0;k<16;k++)r[k]+=z*w[k];}}}
int main(int argc,char**argv){need(argc==4,"usage: regenerate seed.bin output_prefix max_degree");int maxd=atoi(argv[3]);need(maxd>=2&&maxd<=6,"degree");string prefix=argv[2];vector<Row>rows(1);vector<vector<double>>paircoef(1);vector<long double>pb(1);vector<vector<Split>>splits;unordered_map<string,int> index;vector<string>all;vector<int>start(8);for(int d=0;d<=maxd;d++){start[d]=all.size();for(auto&w:words(d)){index[w]=all.size();all.push_back(w);}}start[maxd+1]=all.size();rows.resize(all.size());paircoef.resize(all.size());pb.resize(all.size());splits.resize(all.size());
 ifstream f(argv[1],ios::binary);need(bool(f),"seed open");for(int i=0;i<11;i++){f.read((char*)rows[i].v.data(),D*4);need(bool(f),"seed size");rows[i].finish();}need(f.peek()==EOF,"extra seed data");
 for(int i=0;i<int(all.size());i++){auto&w=all[i];vector<Split>v;for(unsigned mask=0;mask<(1u<<w.size());mask++){string a,b;for(unsigned j=0;j<w.size();j++)((mask>>j)&1?a:b).push_back(w[j]);v.push_back({index.at(a),index.at(b)});}sort(v.begin(),v.end(),[](Split a,Split b){return tie(a.a,a.b)<tie(b.a,b.b);});v.erase(unique(v.begin(),v.end(),[](Split a,Split b){return a.a==b.a&&a.b==b.b;}),v.end());splits[i]=move(v);}
 Solver solver(rows[0]);array<double,E>zero{};for(int i=1;i<11;i++)solver.verify(rows[i],zero.data());paircoef[0].assign(NP,0);pair_add(paircoef[0].data(),rows[0],rows[0]);pb[0]=(long double)rows[0].height*rows[0].height;array<double,E> c0{};contraction(c0.data(),paircoef[0].data(),rows[0]);for(int a=0;a<16;a++)for(int b=0;b<16;b++)for(int c=0;c<16;c++)need(c0[256*a+16*b+c]==(a%4==b/4&&a/4==c/4&&b%4==c%4?16:0),"constant tensor");
 for(int i=1;i<11;i++){paircoef[i].assign(NP,0);for(auto [a,b]:splits[i]){pair_add(paircoef[i].data(),rows[a],rows[b]);pb[i]+=(long double)rows[a].height*rows[b].height;}}
 for(int d=2;d<=maxd;d++){
  int lo=start[d],hi=start[d+1],height=0;long double maxbound=0;double t=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic,4) reduction(max:height,maxbound)
  for(int i=lo;i<hi;i++){
   vector<double> p(NP,0);long double bnd=0;for(auto [a,b]:splits[i])if(a!=i&&b!=i){long double h=(long double)rows[a].height*rows[b].height;bnd+=h;need(bnd<4503599627370496.0L,"pair overflow");pair_add(p.data(),rows[a],rows[b]);}
   array<double,E> R{};long double rb=48*bnd*rows[0].height;for(auto[a,b]:splits[i])if(a!=0&&b!=0)rb+=48*pb[a]*rows[b].height;need(rb<4503599627370496.0L,"tensor bound exceeds exact binary64");contraction(R.data(),p.data(),rows[0]);for(auto[a,b]:splits[i])if(a!=0&&b!=0)contraction(R.data(),paircoef[a].data(),rows[b]);solver.solve(rows[i],R.data());height=max(height,rows[i].height);maxbound=max(maxbound,rb);
   if(d<maxd){bnd+=2*(long double)rows[i].height*rows[0].height;need(bnd<4503599627370496.0L,"complete pair overflow");pair_add(p.data(),rows[0],rows[i]);pair_add(p.data(),rows[i],rows[0]);paircoef[i]=move(p);pb[i]=bnd;}
  }
  ofstream out(prefix+to_string(d)+".bin",ios::binary);for(int i=lo;i<hi;i++)out.write((char*)rows[i].v.data(),D*4);need(bool(out),"write output");cerr<<"PASS degree "<<d<<" rows "<<hi-lo<<" max "<<height<<" exact residual bound "<<fixed<<maxbound<<" seconds "<<omp_get_wtime()-t<<"\n";
 }
}
