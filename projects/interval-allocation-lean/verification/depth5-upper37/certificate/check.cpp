// Standalone closure checker for the depth-five threshold certificate.
// Build with g++ -O3 -std=c++20. No code from the minimax solver is linked.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>
using namespace std;
using Word=uint64_t;
using Flags=array<int,32>;
using Owners=array<int,25>;
using Wide=unsigned __int128;
int K,B,W,N,stages[3];
struct Key {
    Word flags; Wide labels;
    bool operator==(const Key&) const = default;
};
struct Hash { size_t operator()(const Key& k) const {
    auto x=k.flags*0x9e3779b185ebca87ULL;
    return x^((Word(k.labels)^Word(k.labels>>64))*0xc2b2ae3d27d4eb4fULL);
}};
int base(int v) { return 16>>(31-__builtin_clz((unsigned)v)); }
int threshold(int v,int step) {
    if(!step)return 0;
    int value=B*base(v);
    while(--step){
        int next=K;
        for(int s:stages)if(s*W>value)next=min(next,s*W);
        value=next;
    }
    return min(value,K);
}
int target(int low){
    for(int s:stages)if(s*W>low)return min(K,s*W);
    return K;
}
bool contains(int ancestor,int node) {
    while(node>ancestor)node/=2;
    return node==ancestor;
}
Key orbit(const Flags& f,const Owners& cells) {
    // First occupied physical cell sorts nonempty subtrees. Complete,
    // recursively packed flag words sort subtrees which own no cell.
    array<int,32> first, left{}, right{}, mapping{};
    array<Word,32> word{};
    first.fill(N);
    for(int j=0;j<N;j++) if(cells[j])first[cells[j]]=min(first[cells[j]],j);
    for(int v=31;v>=1;--v){
        word[v]=f[v];
        if(v>=16)continue;
        int a=2*v,b=2*v+1;
        if(pair(first[b],word[b])<pair(first[a],word[a])) swap(a,b);
        left[v]=a;right[v]=b;
        first[v]=min({first[v],first[a],first[b]});
        int subtree_nodes=base(v)-1;
        word[v]|=(word[a]<<2)|(word[b]<<(2+2*subtree_nodes));
    }
    mapping[1]=1;
    for(int v=1;v<16;v++){
        mapping[left[v]]=2*mapping[v];mapping[right[v]]=2*mapping[v]+1;
    }
    Key result{};
    for(int v=2;v<32;v++)result.flags |= Word(f[v])<<(2*(mapping[v]-2));
    for(int j=0;j<N;j++)result.labels |= Wide(mapping[cells[j]])<<(5*j);
    return result;
}
Flags weights(const Flags& f,int exclude=0){
    Flags w{};
    for(int i=31;i>=1;--i){
        bool allowed=!exclude||(!contains(exclude,i)&&!contains(i,exclude));
        int self=i!=1 && allowed ? threshold(i,f[i]) : 0;
        w[i]=max(self,i>=16 ? 0 : w[2*i]+w[2*i+1]);
    }
    return w;
}
bool legal(const Flags& f){
    auto w=weights(f);
    if(w[1]>=K)return false;
    // A flagged antichain certifying an ancestor threshold requires that
    // this ancestor's flag has already been raised (ancestor-first order).
    for(int i=2;i<32;i++)
        if(w[i]>=threshold(i,f[i]+1))return false;
    return true;
}
int main(int argc,char**argv)try{
    if(argc!=9)throw runtime_error("usage: check K B W N first second third certificate");
    K=atoi(argv[1]);B=atoi(argv[2]);W=atoi(argv[3]);N=atoi(argv[4]);
    for(int j=0;j<3;j++)stages[j]=atoi(argv[5+j]);
    if(K<=0||B<=0||W<=0||N<1||N>25||stages[0]<1||stages[1]<=stages[0]||
       stages[2]<=stages[1]||stages[2]*W<K)throw runtime_error("invalid game");
    ifstream input(argv[8]);
    if(!input)throw runtime_error("cannot open certificate");
    unordered_set<Key,Hash> states;
    vector<pair<Flags,Owners>> originals;
    Word f,lo,hi;
    while(input>>f){
        if(!(input>>lo>>hi))throw runtime_error("truncated");
        Wide g=lo|(Wide(hi)<<64);
        if((f>>60) || (g>>(5*N)))throw runtime_error("bad encoding");
        Flags flags{};Owners cells{};
        for(int i=2;i<32;i++){
            flags[i]=(f>>(2*(i-2)))&3;
            if(threshold(i,flags[i])>=K)throw runtime_error("bad flag");
        }
        for(int j=0;j<N;j++){
            cells[j]=(g>>(5*j))&31;
            if(cells[j]>0 && (cells[j]<2||flags[cells[j]]==0))
                throw runtime_error("invalid owner");
        }
        if(!legal(flags))throw runtime_error("inconsistent flags");
        if(states.insert(orbit(flags,cells)).second)
            originals.emplace_back(flags,cells);
    }
    if(!input.eof()||!states.contains(Key{}))throw runtime_error("bad initial state");
    long long moves=0;
    for(auto& [flags,cells]:originals)for(int v=2;v<32;v++){
        Flags next=flags;
        int t=threshold(v,++next[v]);
        if(t>=K||!legal(next))continue;
        // All weights are in units of 1/K. Outside is the heaviest antichain
        // among vertices incomparable with v.
        int outside=weights(next,v)[1];
        int units=min(target(t),K-outside);
        int count=(units+W-1)/W;
        bool found=false;
        for(int start=0;start+count<=N && !found;start++){
            Owners reply=cells;bool fits=true;
            for(int j=start;j<start+count;j++){
                int old=cells[j];
                if(!old || (old!=v && contains(old,v)))reply[j]=v;
                else if(v>=16||!contains(v,old)){fits=false;break;}
            }
            if(fits && states.contains(orbit(next,reply)))found=true;
        }
        if(!found)throw runtime_error("no certified response");
        moves++;
    }
    cout<<"OK: "<<states.size()<<" states, "<<moves<<" legal raising moves\n";
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
