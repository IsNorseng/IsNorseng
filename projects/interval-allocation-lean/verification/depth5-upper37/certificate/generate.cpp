#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
#include <tuple>
#include <fstream>
#include <unordered_map>
using namespace std;
// Heap indices 1..31. 0 is unowned. Reserve cells have length W/K.
using U=uint64_t;
using G=unsigned __int128;
int K,N,W,B,M; int stages[3]; long long limit;
int thresholds[32][4], len[32][4], countf[32];
struct State { U f=0; G g=0; };
struct Key { U f; G g; bool operator==(const Key&)const=default; };
struct Hash { size_t operator()(Key k) const {
  return (k.f*0x9e3779b97f4a7c15ULL)^((U(k.g)^(U(k.g)>>23)^U(k.g>>64))*0xbf58476d1ce4e5b9ULL);
}};
unordered_map<Key,bool,Hash> memo;
long long explored=0;
bool extract=false;
set<array<U,3>> certificate;
int flag(U f,int i){return (f>>(2*(i-2)))&3;}
int label(G g,int j){return (g>>(5*j))&31;}
bool ancestor(int a,int b){while(b>a)b/=2;return a==b;}
int weight(U f,int i=1){
  int w=i==1?0:thresholds[i][flag(f,i)];
  if(i<16)w=max(w,weight(f,2*i)+weight(f,2*i+1));
  return w;
}
// Canonicalize sibling swaps by sorting signatures. Each signature lists
// flag order and physical-cell ownership markers in the subtree.
struct Canon {
  array<U,32> low{},high{};
  array<int,32> ren{};
  array<bool,16> swap{};
  void build(State s) {
    for(int j=0;j<N;j++){int x=label(s.g,j); if(x) high[x]|=1ULL<<j;}
    for(int i=31;i>=2;i--){
      int shift=(i>=16?0:i>=8?4:i>=4?12:28);
      low[i]=flag(s.f,i);
      if(i<16){
        int a=i*2,b=a+1;
        if(make_pair(high[a],low[a])<make_pair(high[b],low[b])){std::swap(a,b);swap[i]=true;}
        high[i]|=high[a]|high[b];
        low[i]|=(low[a]<<2)|(low[b]<<(shift));
      }
    }
    swap[1]=make_pair(high[2],low[2])<make_pair(high[3],low[3]);
    ren[1]=1;
    for(int i=2;i<32;i++)ren[i]=2*ren[i/2]+((i&1)^swap[i/2]);
  }
};
Key canonical(State s){
  Canon c;c.build(s);
  Key k{0,0};
  for(int i=2;i<32;i++)k.f|=U(flag(s.f,i))<<(2*(c.ren[i]-2));
  for(int j=0;j<N;j++)k.g|=G(c.ren[label(s.g,j)])<<(5*j);
  return k;
}
struct Move { int v, need; U f; };
unordered_map<U,vector<Move>> transition;
const vector<Move>& moves(U f) {
 auto [it,inserted]=transition.try_emplace(f); if(!inserted)return it->second;
 auto& out=it->second;
 for(int i=2;i<32;++i){
  int h=flag(f,i); if(h==countf[i])continue;
  U nf=f+(1ULL<<(2*(i-2)));
  if(weight(nf)>=K)continue;
  bool allowed=true;
  for(int a=i/2;a>1;a/=2){
   int j=flag(nf,a)+1;
   if(j<=countf[a]&&thresholds[a][j]<=weight(nf,a)){allowed=false;break;}
  }
  if(!allowed)continue;
  int outside=0; for(int x=i;x>1;x/=2)outside+=weight(nf,x^1);
  out.push_back({i,min(len[i][h+1],(K-outside+W-1)/W),nf});
 }
 sort(out.begin(),out.end(),[](auto a,auto b){return pair{a.need,a.v}>pair{b.need,b.v};});
 return out;
}
// For each possible subtree, bound the number of additional cells which its
// depth-4 nodes can force the manager to purchase, regardless of placement.
// A separate dynamic program on the finite flag tree computes these values.
unordered_map<U,array<unsigned,32>> volume;
const array<unsigned,32>& bounds(U f){
 auto [it,added]=volume.try_emplace(f);
 auto& v=it->second;
 if(!added)return v;
 for(auto m:moves(f)){
  auto future=bounds(m.f);
  for(int n=1;n<32;n++)v[n]=max<int>(v[n],future[n]+(m.v>=16&&ancestor(n,m.v)?m.need:0));
 }
 return v;
}
bool win(State s){
 Key k=canonical(s);
 if(extract){
   auto it=memo.find(k); if(it==memo.end()||!it->second)return false;
   if(!certificate.insert({k.f,U(k.g),U(k.g>>64)}).second)return true;
 } else if(auto it=memo.find(k);it!=memo.end())return it->second;
 s={k.f,k.g};
 if(!extract&&++explored>limit){cout<<"unresolved "<<explored<<endl;exit(3);}
 // Previously granted client cells can never serve another fresh request.
 // An available cell must be free, owned by a strict ancestor, or held by
 // an internal node of the subtree. Disregarding contiguity is safe here.
 auto const &v=bounds(s.f);
 array<int,32> own{},sub{};
 for(int j=0;j<N;j++)own[label(s.g,j)]++;
 for(int i=15;i>=1;i--)sub[i]=own[i]+sub[2*i]+sub[2*i+1];
 for(int i=1;i<32;i++)if(v[i]){
   int available=own[0]+sub[i];
   for(int a=i/2;a;a/=2)available+=own[a];
   if(v[i]>static_cast<unsigned>(available)){if(!extract)memo.emplace(k,false);return false;}
 }
 for(auto m:moves(s.f)){
   int i=m.v, need=m.need;
   struct Candidate {int score;G g;}; vector<Candidate> c;
   for(int j=0;j+need<=N;j++){
     G g=s.g;int score=0;bool ok=true;
     for(int p=j;p<j+need;p++){
       int a=label(g,p);
       if(a==0||(a!=i&&ancestor(a,i))){if(a)score+=8;g=(g&~(G(31)<<(5*p)))|(G(i)<<(5*p));}
       else if(i<16&&ancestor(i,a)){score+=14;}
       else {ok=false;break;}
     }
     if(!ok)continue;
     int l=j>0?label(g,j-1):-1, r=j+need<N?label(g,j+need):-1;
     score+=(l!=0?4:0)+(r!=0?4:0);
     if(l>0&&i/2==l/2)score+=6;
     if(r>0&&i/2==r/2)score+=6;
     c.push_back({score,g});
   }
   // The score orders the search only. Every legal placement is retained.
   stable_sort(c.begin(),c.end(),[](const auto& a,const auto& b){return a.score>b.score;});
   bool works=false;
   for(auto cand:c)if(win({m.f,cand.g})){works=true;break;}
   if(!works){if(!extract)memo.emplace(k,false);return false;}
 }
 if(!extract)memo.emplace(k,true);
 return true;
}
int main(int argc,char**argv){
  if(argc!=9)return 2;
  K=atoi(argv[1]); B=atoi(argv[2]); W=atoi(argv[3]);N=atoi(argv[4]);limit=24000000;
  for(int j=0;j<3;j++)stages[j]=atoi(argv[5+j]);
  M=stages[2];
  if(K<=0 || W<=0 || B<=0 || N<1 || N>25 ||
     stages[0]<1 || stages[1]<=stages[0] || M<=stages[1] || M*W<K)return 2;
  for(int i=2;i<32;i++){
    int t=B*(i>=16?1:i>=8?2:i>=4?4:8);
    for(int k=0;k<3 && t<K;k++)if(stages[k]*W>t){
      int j=++countf[i];thresholds[i][j]=t;len[i][j]=stages[k];t=stages[k]*W;
    }
  }
  if(!win({}))return 1;
  extract=true;
  if(!win({}))return 1;
  ofstream out(argv[8]);
  for(auto [f,g,hi]:certificate)out<<f<<" "<<g<<" "<<hi<<"\n";
  out.close();
  if(!out)return 4;
  cout<<"Winning; explored "<<explored<<"; certificate "<<certificate.size()<<" states\n";
}
