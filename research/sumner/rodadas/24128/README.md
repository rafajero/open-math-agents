# R24128 · Fechamento dos 160 perfis residuais de t=21

No ramo indutivo R4.H2 de Sumner com três sumidouros, sete pais cobrindo pares e corte de custo 25, a R1620 deixou 160 dos 1.924 perfis mínimos não triviais de t=21. Todos têm ordem mínima 15 e oito vértices fora do bloco da árvore. Os tamanhos e números de ligações definem 40 estruturas. Cada estrutura ocorre com os quatro vetores de custos (17,4,0,0), (18,2,1,0), (19,0,2,0), (19,1,0,1). Esses vetores dão multiplicidades dos custos 1 a 4.

| Tamanhos das componentes | Estruturas | Perfis | Marcações saturadas verificadas |
|---|---:|---:|---:|
| Oito unitárias |4|16|85.362|
| Seis unitárias e uma de ordem 2 |7|28|98.823|
| Cinco unitárias e uma de ordem 3 |6|24|50.679|
| Quatro unitárias e duas de ordem 2 |7|28|30.882|
| Quatro unitárias e uma de ordem 4 |4|16|24.478|
| Três unitárias e componentes de ordens 2 e 3 |7|28|11.024|
| Duas unitárias e três de ordem 2 |5|20|1.440|
| Total |40|160|302.688|

## Capacidade e reserva universal

Na ordem 15 há 2·15−2−7=21 sítios exteriores no torneio. Como t=21, todos têm custo positivo: nenhum perfil dispõe de um sítio universal (custo zero). Em ordem 15+k há 2k zeros. Por R1620, a compressão diminui só partes não unitárias, conserva as ligações e retira dois zeros por unidade retirada. Uma componente de ordem mínima a solicita w=max(1,2a−2) vagas com o mesmo conjunto de cores de fronteira. A indução nas componentes reais e a colagem R3620 se aplicam uma vez obtidas reservas disjuntas.

Nos 40 tipos, W=Σw≤10. A soma das incidências de cores nas listas de vagas é no máximo 22. As vagas que pedem mais de uma cor são no máximo sete e a união de suas cores tem tamanho no máximo quatro. Esses limites seguem da contagem com os números de ligações como majorantes; audit.py os verifica tipo por tipo. Escreva d para o número total de ligações e b para a soma das ligações das partes não unitárias. Vale também 7−b>d−7 em cada tipo.

## Colunas leves ou uma cor livre

Escreva p para o maior número de sítios positivos que omitem alguma cor. Se p≤11, cada demanda simples tem pelo menos dez candidatos. Nas sete translações, cada uma das 25 omissões atinge a união das demandas múltiplas no máximo quatro vezes. Alguma translação tem no máximo ⌊100/7⌋=14 incompatíveis. Os pelo menos sete positivos que restam aceitam todas as vagas múltiplas. Aloque-as primeiro e complete as simples por escolha sucessiva. Os zeros extras são devolvidos às partes que cresceram.

Se p≥12 e existe uma cor x ausente da fronteira, mande x à coluna P de frequência p, segundo o argumento abaixo. Se todas as cores são exigidas e k≥1, há pelo menos 7−b cores fora dos destinos das partes não unitárias. Entre d ligações que atingem sete cores, no máximo d−7 cores aparecem mais de uma vez. Logo alguma cor x fora dos destinos das partes não unitárias aparece em exatamente uma ligação e em uma única vaga, pertencente a uma componente unitária. Reserve um zero para essa componente inteira. Na lista das vagas positivas, substitua a sua vaga por uma cópia da demanda de uma parte que cresceu. Todas as listas agora evitam x. O número de incidências é no máximo 22−1+3=24. Essa parte recebe um zero a menos que o dobro de seu crescimento e as demais recebem suas cotas integrais. A vaga positiva adicional e os 2k−1 zeros completam a extensão mesmo com crescimento simultâneo. Com cor ausente, não há substituição e restituem-se normalmente os 2k zeros.

Fixe x→P. Há três automorfismos afins de Paley(7) com essa imagem, de multiplicadores 1,2,4. Para uma segunda coluna S mais frequente, distinta de P, as três preimagens de S são distintas. Como há no máximo 24 incidências, uma dessas preimagens aparece em no máximo oito vagas. Use esse movimento. Toda vaga evita P e tem pelo menos 21−(25−p)≥8 candidatos. Se a frequência de S é pelo menos dois, uma vaga que evita também S possui pelo menos 21−(25−p−2)≥10 candidatos. Se a frequência de S é no máximo um, cada vaga evita P e perde no máximo três candidatos. Aloque primeiro as até oito vagas que pedem S e depois as outras, até W≤10. Obtém-se a injeção requerida por Hall.

## Ordem mínima com as sete cores exigidas

Com as sete cores na fronteira e ausência de zero, o bloco original pode ter uma vaga sem candidato (por exemplo, todos os positivos omitem a mesma cor). Para esse subcaso enumeramos as árvores admissíveis e procuramos outro bloco. A floresta inicial percorre o catálogo imersível exaustivo R103. As componentes exteriores usam todas as orientações, até troca de nomes: ponto, aresta, caminho de ordem três e, em ordem quatro, caminho ou estrela com todos os sentidos possíveis. Para cada componente escolhem-se destinos distintos (dois arcos ao mesmo destino formariam ciclo) e os respectivos extremos emissores. Completam-se as folhas simples por multiconjuntos, exigindo a cobertura das sete cores. Retêm-se os grafos com 15 vértices, 14 arestas, sem ciclos, três sumidouros e pelo menos sete folhas, pois 3L≥19. Não é preciso impor as demais condições oficiais para um certificado suficiente.

Em 34 estruturas esse procedimento gera 302.688 marcações, contadas com possíveis isomorfismos. Nas outras seis, de IDs 21,29,36,37,38,39 na ordem lexicográfica do gerador (base zero), nenhum caso satisfaz esses filtros de saturação. Todas as marcações geradas admitem um bloco terminal de sete, imersível em Paley(7), com h destinos e capacidade exterior W' tais que W'+⌊25h/7⌋≤21. A média nas sete translações, como na R24123, fornece W' positivos simultaneamente compatíveis, suficientes para a colagem. O verificador independente reconstrói a árvore de entrada, seu perfil, os arcos e componentes, a terminalidade, a permutação, os destinos e todas as capacidades de saída. Assim se dispensa qualquer sítio universal na ordem mínima.

## Reprodução, evidência e continuidade

Use generate.py seguido por assemble.cpp (C++17, argumento: catálogo 103/forests.tsv). Cada linha resultante contém o índice da estrutura e 14 arcos codificados como 15x+y. Remova o índice antes de enviar as linhas a verify.cpp; a saída contém máscara do bloco, máscara dos destinos, capacidade e permutação. Passe a listagem original com índices e os certificados a audit.py. No histórico SQLite, os arcos são bytes 15x+y em ordem, e a permutação é uma sequência de sete bytes. Os registros de perfil remetem ao índice e às testemunhas correspondentes.

Prova escrita assistida por verificação finita. Cinco lemas numéricos auxiliares compilados em Lean 4.33.1, com inspeção de axiomas; o censo e a colagem completa são externos ao Lean. Fontes consultadas: R103, R1620, R3620, R24123, R24126–27 e o quadro de R4.H2. A cobertura deste ramo passa a t≤21; restam 36 perfis residuais de t=22 na R1620. O enunciado integral de R4.H2 e a conjectura de Sumner permanecem pendentes.

## Sumner24128.lean

```
import Lean
namespace Sumner24128

theorem light (bad : Fin 7 → Nat)
    (budget : bad 0 + bad 1 + bad 2 + bad 3 + bad 4 + bad 5 + bad 6 ≤ 100) :
    ∃ i, 7 ≤ 21 - bad i := by
  apply Classical.byContradiction
  intro no
  have bound (i : Fin 7) : 15 ≤ bad i := by
    have h : ¬ 7 ≤ 21 - bad i := fun h => no ⟨i,h⟩
    omega
  have := bound 0
  have := bound 1
  have := bound 2
  have := bound 3
  have := bound 4
  have := bound 5
  have := bound 6
  omega

theorem secondPreimage (a b c : Nat) (h : a+b+c ≤ 24) :
    a ≤ 8 ∨ b ≤ 8 ∨ c ≤ 8 := by omega

theorem frequent (p s : Nat) (budget : p+s ≤ 25) (heavy : 12 ≤ p) :
    8 ≤ 21-(25-p) ∧ (2 ≤ s → 10 ≤ 21-(25-p-s)) := by omega

theorem lift (k : Nat) (h : 0 < k) : 1+(2*k-1)=2*k := by omega
theorem minimumUniversal (k : Nat) : (2*(15+k-7)+5)-21 = 2*k := by omega
#print axioms minimumUniversal
#print axioms light
#print axioms secondPreimage
#print axioms frequent
#print axioms lift
end Sumner24128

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
 vector<vector<int>> cores;
 while(getline(file,line)){auto t=line.find('\t');auto u=line.find('\t',t+1);if(u==t+1)continue;
  stringstream ss(line.substr(0,t));int x,y;char arrow;vector<int> arcs;
  while(ss>>x>>arrow>>y)arcs.push_back(15*x+y);
  cores.push_back(arcs);
 }
 while(getline(cin,line)){stringstream ss(line);int id,e;ss>>id;vector<int> exterior;while(ss>>e)exterior.push_back(e);
  for(auto &core:cores){if(core.size()+exterior.size()!=14)continue;
   int parent[15],deg[15]={},src=0;for(int i=0;i<15;i++)parent[i]=i;
   auto root=[&](int x){while(parent[x]!=x)x=parent[x];return x;};
   bool tree=true;for(auto group:{&core,&exterior})for(auto a:*group){int x=a/15,y=a%15;
    src|=1<<x;deg[x]++;deg[y]++;int i=root(x),j=root(y);if(i==j)tree=false;parent[i]=j;}
   int leaves=0;for(int d:deg)leaves+=d==1;
   if(!tree||__builtin_popcount(src)!=12||leaves<7)continue;
   cout<<id;for(auto group:{&core,&exterior})for(auto a:*group)cout<<" "<<a;cout<<"\n";
  }
 }
}

```

## audit.py

```
"""Check census certificates and the uniform bounds on the remaining profiles."""
import ast,csv,sys
from collections import Counter
from pathlib import Path
root=Path(__file__).resolve().parents[1]
with (root/'621-1620/residuals.tsv').open() as f:
    profiles=sorted({ast.literal_eval(r['(size,ports)']) for r in csv.DictReader(f,delimiter='\t') if r['t']=='21'})
counts=Counter()
for i,shape in enumerate(profiles):
    assert sum(a for a,d in shape)==8
    w=[max(1,2*s-2) for s,d in shape]
    assert sum(w)<=10 and sum(a*d for a,(s,d) in zip(w,shape))<=22
    assert sum(d for s,d in shape if d>1)<=4
    assert sum(a for a,(s,d) in zip(w,shape) if d>1)<=7
    assert 7-sum(d for s,d in shape if s>1)>sum(d for s,d in shape)-7
    counts[i]=0
for line,cert in zip(open(sys.argv[1]),open(sys.argv[2]),strict=True):
    i,*edges=map(int,line.split())
    E=[divmod(e,15) for e in edges]
    orig=set(range(7))
    assert len(E)==14 and len(set(E))==14 and len({x for x,y in E})==12
    assert all(y in orig for x,y in E if x in orig)
    degrees=Counter(v for e in E for v in e)
    assert len(degrees)==15 and sum(n==1 for n in degrees.values())>=7
    tree=[{v} for v in range(15)]
    ext=[{v} for v in range(7,15)]
    for x,y in E:
        for groups in ([tree, ext] if min(x,y)>=7 else [tree]):
            a,b=(next(g for g in groups if v in g) for v in (x,y))
            assert a is not b
            groups.remove(b);a.update(b)
    assert len(tree)==1
    assert {y for x,y in E if x>=7 and y<7}==orig
    assert tuple(sorted((len(g),sum(x in g and y<7 for x,y in E)) for g in ext))==profiles[i]
    m,h,W,perm=cert.split()
    B=[v for v in range(15) if int(m)>>v&1]
    q=dict(zip(B,map(int,perm),strict=True))
    assert sorted(q.values())==list(range(7))
    for u,v in E:
        if u in B:assert v in B and (q[v]-q[u])%7 in (1,2,4)
    ports={v for u,v in E if u not in B and v in B}
    assert sum(1<<v for v in ports)==int(h)
    comps=[{v} for v in range(15) if v not in B]
    for u,v in E:
        if u not in B and v not in B:
            a,b=(next(g for g in comps if x in g) for x in (u,v))
            assert a is not b
            comps.remove(b);a.update(b)
    w=sum(max(1,2*len(g)-2) for g in comps)
    assert w==int(W) and w+25*len(ports)//7<=21
    counts[i]+=1
print(sorted(counts.items()),sum(counts.values()))
assert len(counts)==40 and all(counts[i]>0 for i in range(4))

```

## generate.py

```
"""Enumerate saturated exterior markings. Output a shared template and compatible core IDs."""
import ast,csv,itertools as it
from pathlib import Path
root=Path(__file__).resolve().parents[1]
profiles=sorted({ast.literal_eval(r['(size,ports)']) for r in csv.DictReader((root/'621-1620/residuals.tsv').open(),delimiter='\t') if r['t']=='21'})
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
        # Two links from a connected component to the same target form a cycle.
        choices.append([(internal+list(zip(src,dst)),set(dst)) for internal in orientations
            for dst in it.combinations(range(7),d) for src in it.product(vs,repeat=d)])
    for groups in it.product(*choices):
        dst=set().union(*(g[1] for g in groups)); missing=sorted(V-dst)
        if len(missing)>singles:continue
        for extra in it.combinations_with_replacement(range(7),singles-len(missing)):
            E=[(7+i,v) for i,v in enumerate(sorted(missing+list(extra)))]+[e for g in groups for e in g[0]]
            print(sid,*[15*x+y for x,y in E])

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
 for(int b=0;b<32768;b++)if(__builtin_popcount(b)==7)blocks.push_back(b);
 array<int,14> code;
 while(cin>>code[0]){
  for(int j=1;j<14;j++)cin>>code[j];
  int out[15]={},adj[15]={};
  for(int e:code){int x=e/15,y=e%15;out[x]|=1<<y;adj[x]|=1<<y;adj[y]|=1<<x;}
  bool found=false;
  for(int b:blocks){
   int c=32767^b,ports=0;bool terminal=true;
   for(int x=0;x<15;x++)if((b>>x)&1){if(out[x]&c){terminal=false;break;}}else ports|=out[x]&b;
   if(!terminal)continue;
   int w=0,left=c;
   while(left){int seen=0,front=left&-left;
    while(front){int v=__builtin_ctz(front);front&=front-1;seen|=1<<v;front|=adj[v]&c&~seen;}
    left&=~seen;w+=max(1,2*__builtin_popcount(seen)-2);}
   if(w+25*__builtin_popcount(ports)/7>21)continue;
   array<int,7> q={0,1,2,3,4,5,6};int pos[15]={},j=0;
   for(int x=0;x<15;x++)if((b>>x)&1)pos[x]=j++;
   do{bool ok=true;
    for(int e:code)if(b&(1<<(e/15))){int diff=(q[pos[e%15]]-q[pos[e/15]]+7)%7;if((22&(1<<diff))==0){ok=false;break;}}
    if(ok){cout<<b<<" "<<ports<<" "<<w<<" ";for(int v:q)cout<<v;cout<<"\n";found=true;break;}
   }while(next_permutation(q.begin()+1,q.end())); // translation normalizes q[0]=0
   if(found)break;
  }
  if(!found)cout<<"FAIL\n";
 }
}

```
