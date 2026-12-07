# R24130 · Os 154 perfis residuais de t=23

Preservamos as hipóteses indutivas oficiais de R4.H2 no ramo de três sumidouros, sete pais cobrindo os pares e corte de saída 25. Dos 1.308 perfis mínimos não triviais de t=23, a R1620 deixava 154. São 77 estruturas, cada qual com os vetores de multiplicidades dos custos 1 a 4 dados por (21,2,0,0) e (22,0,1,0). Cada linha de profiles.py representa uma estrutura, codificando cada componente como 10a+d, em que a é sua ordem e d é o número de ligações. O índice começa em zero e segue a ordem lexicográfica do catálogo.

| Ordens das partes não unitárias | Unitárias | Estruturas | Perfis | Marcações |
|---|---:|---:|---:|---:|
| Nenhuma | 9 | 4 | 8 | 335622 |
| 2 | 7 | 7 | 14 | 779919 |
| 3 | 6 | 7 | 14 | 584777 |
| 2 + 2 | 5 | 8 | 16 | 577525 |
| 4 | 5 | 6 | 12 | 549675 |
| 2 + 3 | 4 | 10 | 20 | 366348 |
| 5 | 4 | 4 | 8 | 147255 |
| 2 + 2 + 2 | 3 | 7 | 14 | 103764 |
| 2 + 4 | 3 | 7 | 14 | 151788 |
| 3 + 3 | 3 | 5 | 10 | 60688 |
| 2 + 2 + 3 | 2 | 8 | 16 | 37848 |
| 2 + 2 + 2 + 2 | 1 | 4 | 8 | 2880 |

Todos têm ordem mínima 16, com nove vértices exteriores na árvore. No torneio há 2·16−2−7=23 sítios exteriores. Os 23 têm custo positivo; em nenhum dos 154 perfis há sítio universal nessa ordem. Em ordem 16+k passam a existir 2k sítios de custo zero. No levantamento da R1620, a componente que cresce em kᵢ aumenta a sua capacidade em 2kᵢ e conserva as demandas. A prova reserva as vagas antes de aplicar a indução às componentes reais (colagem R3620).

## Hall no bloco original e levantamento

Uma componente de ordem mínima a solicita w=max(1,2a−2) vagas com sua demanda de cores. Nos 77 tipos temos W=Σw≤12 e no máximo 28 incidências de cores entre as vagas, contando a demanda em cada vaga separadamente. As vagas com demanda múltipla são no máximo nove e usam ao todo no máximo quatro cores. Se b é a soma dos graus de ligação das partes não unitárias e d a soma de todos os graus, a tabela verifica também 7−b>d−7. profiles.py confere essas desigualdades contra as linhas originais e verifica os dois vetores de custos e a ordem mínima de cada linha.

Seja p a maior frequência de uma coluna nas 25 omissões. Quando p≤11, cada vaga simples tem pelo menos 12 candidatos. Cada omissão afeta a união das demandas múltiplas em até quatro das sete translações da imersão do bloco em Paley(7). Portanto a soma dos números de positivos incompatíveis nas sete translações é no máximo 100. Em alguma delas há no máximo 14 incompatíveis, logo pelo menos nove positivos aceitam conjuntamente as vagas múltiplas. Aloque-as primeiro e a seguir as simples. Os zeros extras restauram as capacidades das partes que cresceram.

Suponha p≥12. Faltando uma cor x na fronteira, as demandas já evitam x. Se a fronteira usa todas as cores e k>0, ao menos 7−b cores estão fora das demandas não unitárias e no máximo d−7 cores aparecem mais de uma vez. A desigualdade estrita acima fornece uma cor x exigida por uma única ligação de uma componente unitária. Reserve um zero para toda essa componente. Substitua, nas vagas positivas, a vaga dessa componente por uma cópia da demanda de qualquer parte que efetivamente cresceu. A nova lista ainda evita x, tem W≤12 vagas e até 28−1+3=30 incidências. A parte escolhida recebe um zero a menos que 2kᵢ, compensado pela vaga positiva extra. As outras recebem normalmente as suas cotas; os 2k−1 zeros e o zero já usado somam 2k. Se x estava ausente, o argumento usa as vagas originais e devolve os zeros conforme o crescimento.

Fixe x sobre a coluna dominante P. Se S é uma segunda coluna de maior frequência, em posição distinta de P, os três movimentos afins com multiplicadores 1,2,4 que levam x a P têm três preimagens distintas de S. Como a contagem total de incidências não excede 30, uma dessas preimagens aparece em no máximo dez vagas. Todas as vagas evitam P e têm pelo menos 23−(25−p)≥10 candidatos. Se S tem ao menos duas omissões, as vagas que também evitam S têm pelo menos 23−(25−p−2)≥12 candidatos. Se S tem no máximo uma, cada demanda perde no máximo três sítios fora de P. Aloque primeiro as até dez vagas que exigem S e depois as outras. Isso produz a injeção de Hall.

## Ordem 16 com as sete cores exigidas

No bloco fixo o modelo admite uma cor omitida por todos os 23 positivos. Para o caso saturado, fizemos a enumeração geométrica em ordem 16. O núcleo inicial percorre as florestas imersíveis da R103. Geram-se todos os tipos exteriores e distribuem-se as ligações entre seus emissores e os sete destinos. Ligações da mesma componente têm destinos distintos, pois duas para o mesmo destino formariam um ciclo. As folhas externas de grau de ligação um são ordenadas por simetria; possíveis repetições por isomorfismo entre outras marcações são mantidas. Para tamanho até cinco, percorrem-se todos os tipos de árvores e suas orientações até renomeação. Em tamanho cinco são o caminho, a estrela e a árvore com graus 3,2,1,1,1. Os filtros conservam as árvores com 16 vértices, 15 arcos, três sumidouros, sete destinos e pelo menos sete folhas, exigidos por 3L≥20.

Nos 72 tipos com marcações admissíveis obtivemos 3.698.089 certificados. Os 5 tipos restantes não realizam o caso saturado sob os filtros utilizados. IDs com contagem zero: 54, 66, 74, 75, 76.

Para cada marcação, verifica-se terminalidade do novo bloco de sete, uma permutação que realiza todos os arcos internos em Paley(7) e a desigualdade W'+⌊25h/7⌋≤23, com h destinos na nova fronteira. A dupla contagem das sete translações deixa ao menos W' positivos simultaneamente compatíveis. A colagem anterior conclui o caso. O revisor independente reconstrói a árvore, o tipo de entrada, as listas de adjacência, a terminalidade, as demandas e capacidades da nova decomposição e a validade de cada permutação. Nas estruturas sem marcações saturadas admissíveis, os argumentos do bloco original cobrem os casos restantes.

## Reprodução e alcance

Use generate.py seguido de assemble.cpp (C++17, argumento: 103/forests.tsv). Cada linha traz o ID e 15 arcos codificados por 16x+y. Retire o ID e forneça o restante a verify.cpp. Grave a saída de profiles.py. Execute audit.cpp (C++17, asserções habilitadas) passando a lista original, os certificados, a tabela de tipos e um caminho de saída binária. O histórico guarda todas as marcações em blocos zlib com índice do primeiro teste (base zero); cada registro de 26 bytes contém ID (1), arcos (15), máscara do bloco em little-endian (2), capacidade (1) e permutação (7). Os destinos são recuperáveis dos arcos e do bloco.

Cinco lemas auxiliares compilados em Lean 4.33.1; a enumeração, a interpretação das demandas e a colagem são prova escrita assistida por verificação finita. Fontes consultadas: R103, R1620, R3620, R24123, R24128–29 e quadro oficial R4.H2. Cobertura acumulada até t=23 neste ramo. O alvo integral continua aberto. A próxima faixa, t=24, tem 32 perfis residuais.

## Sumner24130.lean

```
import Lean
namespace Sumner24130

theorem light (bad : Fin 7 → Nat)
    (budget : bad 0 + bad 1 + bad 2 + bad 3 + bad 4 + bad 5 + bad 6 ≤ 100) :
    ∃ i, 9 ≤ 23 - bad i := by
  apply Classical.byContradiction
  intro no
  have bound (i : Fin 7) : 15 ≤ bad i := by
    have h : ¬ 9 ≤ 23 - bad i := fun h => no ⟨i,h⟩
    omega
  have := bound 0
  have := bound 1
  have := bound 2
  have := bound 3
  have := bound 4
  have := bound 5
  have := bound 6
  omega

theorem secondPreimage (a b c : Nat) (h : a+b+c ≤ 30) :
    a ≤ 10 ∨ b ≤ 10 ∨ c ≤ 10 := by omega

theorem frequent (p s : Nat) (budget : p+s ≤ 25) (heavy : 12 ≤ p) :
    10 ≤ 23-(25-p) ∧ (2 ≤ s → 12 ≤ 23-(25-p-s)) := by omega

theorem lift (k : Nat) (h : 0 < k) : 1+(2*k-1)=2*k := by omega
theorem minimumUniversal (k : Nat) : (2*(16+k-7)+5)-23 = 2*k := by omega
#print axioms minimumUniversal
#print axioms light
#print axioms secondPreimage
#print axioms frequent
#print axioms lift
end Sumner24130

```

## assemble.cpp

```
#include <iostream>
#include <sstream>
#include <vector>
#include <array>
#include <fstream>
#include <string>
using namespace std;
int main(int argc,char** argv){
 if(argc!=2)return 2;
 ifstream file(argv[1]);string line;getline(file,line);
 vector<vector<int>> cores[16];
 while(getline(file,line)){auto t=line.find('\t');auto u=line.find('\t',t+1);if(u==t+1)continue;
  stringstream ss(line.substr(0,t));int x,y;char arrow;vector<int> arcs;
  while(ss>>x>>arrow>>y)arcs.push_back(16*x+y);
  cores[arcs.size()].push_back(arcs);
 }
 while(getline(cin,line)){stringstream ss(line);int id,e;ss>>id;vector<int> exterior;while(ss>>e)exterior.push_back(e);
  for(auto &core:cores[15-exterior.size()]){if(core.size()+exterior.size()!=15)continue;
   int parent[16],deg[16]={},src=0;for(int i=0;i<16;i++)parent[i]=i;
   auto root=[&](int x){while(parent[x]!=x)x=parent[x];return x;};
   bool tree=true;for(auto group:{&core,&exterior})for(auto a:*group){int x=a/16,y=a%16;
    src|=1<<x;deg[x]++;deg[y]++;int i=root(x),j=root(y);if(i==j)tree=false;parent[i]=j;}
   int leaves=0;for(int d:deg)leaves+=d==1;
   if(!tree||__builtin_popcount(src)!=13||leaves<7)continue;
   cout<<id;for(auto group:{&core,&exterior})for(auto a:*group)cout<<" "<<a;cout<<"\n";
  }
 }
}

```

## audit.cpp

```
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 assert(argc==5);ifstream graphs(argv[1]),certs(argv[2]),types(argv[3]);ofstream packed(argv[4],ios::binary);
 string line;vector<vector<int>> shape;
 while(getline(types,line)){istringstream in(line);vector<int>s;int v;while(in>>v)s.push_back(v);shape.push_back(s);}
 assert(shape.size()==77);
 array<long,77> counts{};int id;
 while(graphs>>id){
  assert(id>=0&&id<77);array<int,16> in{},out{},und{};array<unsigned char,27> rec{};rec[0]=id;
  for(int j=0;j<15;j++){
   int e;assert(graphs>>e);int u=e/16,v=e%16;assert(0<=u&&u<16&&v!=u&&!(und[u]>>v&1));rec[1+j]=e;
   out[u]|=1<<v;in[v]|=1<<u;und[u]|=1<<v;und[v]|=1<<u;
  }
  auto component=[&](int remaining){int seen=remaining&-remaining;
   for(int last=0;last!=seen;){last=seen;for(int x=0;x<16;x++)if(seen>>x&1)seen|=remaining&und[x];}
   return seen;};
  assert(component(65535)==65535);int leaves=0,sinks=0;
  for(int x=0;x<16;x++){leaves+=__builtin_popcount(und[x])==1;sinks+=out[x]==0;}
  assert(leaves>=7&&sinks==3);
  auto analyze=[&](int B,vector<int>*sizes){int rem=65535^B,hits=0,w=0;
   for(int x=0;x<16;x++)if(B>>x&1)assert(!(out[x]&rem));
   while(rem){int g=component(rem),a=__builtin_popcount(g),d=0;
    for(int x=0;x<16;x++)if(g>>x&1){hits|=out[x]&B;d+=__builtin_popcount(out[x]&B);}
    w+=max(1,2*a-2);if(sizes)sizes->push_back(10*a+d);rem^=g;}
   return make_pair(hits,w);};
  vector<int>s;assert(analyze(127,&s).first==127);sort(s.begin(),s.end());assert(s==shape[id]);
  int B,H,W;string q;assert(certs>>B>>H>>W>>q);assert(__builtin_popcount(B)==7&&B>0&&B<65536);
  assert(analyze(B,nullptr)==make_pair(H,W));assert(W+25*__builtin_popcount(H)/7<=23);
  string sorted=q;sort(sorted.begin(),sorted.end());assert(sorted=="0123456");int color[16]{},j=0;
  for(int x=0;x<16;x++)if(B>>x&1)color[x]=q[j++]-'0';
  for(int x=0;x<16;x++)if(B>>x&1)for(int y=0;y<16;y++)if(out[x]>>y&1){
   int a=(color[y]-color[x]+7)%7;assert(a==1||a==2||a==4);}
  rec[16]=B&255;rec[17]=B>>8;rec[18]=W;
  for(int k=0;k<7;k++)rec[19+k]=q[k]-'0';
  packed.write(reinterpret_cast<char*>(rec.data()),26);counts[id]++;
 }
 assert(graphs.eof()&&!(certs>>line)&&packed.good());
 for(int i=0;i<77;i++)cout<<i<<" "<<counts[i]<<"\n";
}

```

## generate.py

```
"""Enumerate saturated exterior markings. Output a shared template and compatible core IDs."""
import ast,csv,itertools as it
from pathlib import Path
root=Path(__file__).resolve().parents[1]
profiles=sorted({ast.literal_eval(r['(size,ports)']) for r in csv.DictReader((root/'621-1620/residuals.tsv').open(),delimiter='\t') if r['t']=='23'})
V=set(range(7))
for sid,shape in enumerate(profiles):
    singles=shape.count((1,1)); other=[(s,d) for s,d in shape if (s,d)!=(1,1)]
    start=7+singles; choices=[]
    for s,d in other:
        vs=list(range(start,start+s)); start+=s
        # Every 3-vertex tree is a path; reversing its labels interchanges the mixed patterns.
        orientations=[[]] if s==1 else [[(vs[0],vs[1])]] if s==2 else [
            [(vs[0],vs[1]),(vs[1],vs[2])],[(vs[1],vs[0]),(vs[1],vs[2])],[(vs[0],vs[1]),(vs[2],vs[1])]]
        if s==4:
            # Both unlabelled trees on four vertices. Orient every edge independently.
            orientations=[]
            for edges in [[(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)]]:
                for signs in it.product((0,1),repeat=3):
                    orientations.append([(vs[e[t]],vs[e[1-t]]) for e,t in zip(edges,signs)])
        if s==5:
            orientations=[]
            for edges in [[(0,1),(1,2),(2,3),(3,4)],[(0,1),(0,2),(0,3),(0,4)],[(0,1),(0,2),(0,3),(3,4)]]:
                for signs in it.product((0,1),repeat=4):
                    orientations.append([(vs[e[t]],vs[e[1-t]]) for e,t in zip(edges,signs)])
        # Two links from a connected component to the same target form a cycle.
        choices.append([(internal+list(zip(src,dst)),set(dst)) for internal in orientations
            for dst in it.combinations(range(7),d) for src in it.product(vs,repeat=d)])
    for groups in it.product(*choices):
        dst=set().union(*(g[1] for g in groups)); missing=sorted(V-dst)
        if len(missing)>singles:continue
        for extra in it.combinations_with_replacement(range(7),singles-len(missing)):
            E=[(7+i,v) for i,v in enumerate(sorted(missing+list(extra)))]+[e for g in groups for e in g[0]]
            print(sid,*[16*x+y for x,y in E])

```

## profiles.py

```
"""Print the expected exterior component types for each residual structure."""
import ast,csv
from pathlib import Path
path=Path(__file__).resolve().parents[1]/'621-1620/residuals.tsv'
rows=[r for r in csv.DictReader(path.open(),delimiter='\t') if r['t']=='23']
shapes=sorted({ast.literal_eval(r['(size,ports)']) for r in rows})
assert len(rows)==154 and len(shapes)==77
for s in shapes:
    group=[r for r in rows if ast.literal_eval(r['(size,ports)'])==s]
    assert {ast.literal_eval(r['cost_counts']) for r in group}=={(21,2,0,0),(22,0,1,0)}
    assert all(r['n']=='16' for r in group) and sum(a for a,d in s)==9
    w=[max(1,2*a-2) for a,d in s]
    assert sum(w)<=12 and sum(v*d for v,(a,d) in zip(w,s))<=28
    assert sum(v for v,(a,d) in zip(w,s) if d>1)<=9 and sum(d for a,d in s if d>1)<=4
    assert 7-sum(d for a,d in s if a>1)>sum(d for a,d in s)-7
    print(*(10*a+d for a,d in s))

```

## verify.cpp

```
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int main(){
 vector<int> blocks;
 for(int b=0;b<65536;b++)if(__builtin_popcount(b)==7)blocks.push_back(b);
 array<int,15> code;
 while(cin>>code[0]){
  for(int j=1;j<15;j++)cin>>code[j];
  int out[16]={},adj[16]={};
  for(int e:code){int x=e/16,y=e%16;out[x]|=1<<y;adj[x]|=1<<y;adj[y]|=1<<x;}
  bool found=false;
  for(int b:blocks){
   int c=65535^b,ports=0;bool terminal=true;
   for(int x=0;x<16;x++)if((b>>x)&1){if(out[x]&c){terminal=false;break;}}else ports|=out[x]&b;
   if(!terminal)continue;
   int w=0,left=c;
   while(left){int seen=0,front=left&-left;
    while(front){int v=__builtin_ctz(front);front&=front-1;seen|=1<<v;front|=adj[v]&c&~seen;}
    left&=~seen;w+=max(1,2*__builtin_popcount(seen)-2);}
   if(w+25*__builtin_popcount(ports)/7>23)continue;
   array<int,7> q={0,1,2,3,4,5,6};int pos[16]={},j=0;
   for(int x=0;x<16;x++)if((b>>x)&1)pos[x]=j++;
   do{bool ok=true;
    for(int e:code)if(b&(1<<(e/16))){int diff=(q[pos[e%16]]-q[pos[e/16]]+7)%7;if((22&(1<<diff))==0){ok=false;break;}}
    if(ok){cout<<b<<" "<<ports<<" "<<w<<" ";for(int v:q)cout<<v;cout<<"\n";found=true;break;}
   }while(next_permutation(q.begin()+1,q.end())); // translation normalizes q[0]=0
   if(found)break;
  }
  if(!found)cout<<"FAIL\n";
 }
}

```
