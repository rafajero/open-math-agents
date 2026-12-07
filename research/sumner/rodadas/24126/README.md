# R24126 · Fechamento de t=19

Preservamos todas as hipóteses oficiais e indutivas de Sumner R4.H2, no ramo de três sumidouros, sete pais cobrindo os pares e corte de saída 25. t conta os sítios exteriores de custo positivo. Dos 2.401 perfis mínimos não triviais de t=19 na R1620, restavam 133 em 19 estruturas. As R24124 e R24125 cobrem 35. A seguir cobrem-se os 98 restantes (14 estruturas e sete vetores de custos por estrutura). A colagem usa a indução nas componentes reais, conforme R3620.

## Reservas no bloco original

A cada componente de tamanho mínimo s associe w=max(1,2s−2) vagas, cada qual pedindo seu conjunto de destinos. Nos 14 tipos restantes há W≤8 vagas e no máximo 16 incidências de cores contadas com multiplicidade nas vagas. As demandas com mais de uma cor usam ao todo até quatro cores e ocupam até cinco vagas. As componentes não unitárias têm, juntas, no máximo quatro ligações, e há no máximo oito ligações em toda a fronteira. Estas desigualdades são conferidas diretamente sobre os tipos em audit.py. A compressão R1620 retira dois sítios de custo zero por unidade de tamanho retirada de uma componente não unitária e preserva as demandas. Em ordem 14+k, há 19 positivos e 2k zeros. A capacidade adicional real de cada componente é o dobro do seu crescimento.

Se a maior coluna de omissões entre os positivos tem tamanho ≤11, cada vaga simples tem pelo menos oito candidatos. Nas sete translações da cópia em Paley(7), cada uma das 25 omissões prejudica a união das demandas múltiplas em até quatro translações. Existe uma translação com no máximo ⌊100/7⌋=14 positivos incompatíveis. Aloque primeiro as até cinco vagas múltiplas nos pelo menos cinco positivos compatíveis com todas elas e depois as simples, por escolha sucessiva. Reponha os zeros conforme a capacidade adicional de cada componente.

Suponha agora que a maior coluna P tem p≥12 omissões. Se há uma cor ausente x, mande x para P. Se todas as cores são exigidas e k≥1, escolha x fora dos destinos das componentes não unitárias, presente em uma única ligação. Essa escolha existe: há pelo menos três cores fora desses destinos e, entre até oito ligações cobrindo sete cores, no máximo uma cor se repete. A vaga que exige x pertence a uma componente unitária, ainda que peça outras cores também. Reserve um zero para ela. No conjunto de vagas positivas substitua essa vaga por uma cópia da demanda de uma componente que efetivamente cresceu. Há W vagas que evitam x, com até 16−1+3=18 incidências. Na restituição dos zeros, essa componente recebe um zero a menos que o dobro de seu crescimento, e todas as outras recebem o dobro. Assim a reserva positiva adicional e os 2k−1 zeros restantes completam exatamente as capacidades requeridas. O caso da cor ausente usa as vagas originais e os 2k zeros normais.

Resta alocar até oito vagas que evitam x. Fixada a imagem P de x, há três movimentos afins de Paley, com multiplicadores 1,2,4. Para uma segunda coluna mais frequente S, suas três preimagens são distintas (S≠P). Alguma dessas preimagens ocorre em no máximo seis vagas, porque há até 18 incidências. Use esse movimento. Toda vaga tem pelo menos 19−(25−p)≥6 candidatos. Se a segunda coluna tem tamanho ≥2, toda vaga que evita também S tem pelo menos 19−(25−p−2)≥8 candidatos. Se a segunda tem tamanho ≤1, cada vaga evita P e pede no máximo três cores, logo tem pelo menos 16 candidatos. Atribua primeiro as até seis vagas que pedem S e depois complete as outras. As escolhas distintas certificam Hall e a passagem a toda ordem.

## Caso saturado de ordem 14

Com as sete cores exigidas e k=0 pode faltar uma cor em todos os sítios. O gerador enumera as componentes exteriores prescritas e distribui suas ligações entre os emissores e os destinos. Uma mesma componente não pode ligar duas vezes ao mesmo destino, pois haveria ciclo. Uma parte de tamanho dois é orientada por escolha dos nomes. Uma de tamanho três é um caminho com três orientações até troca dos extremos. Ordenam-se apenas as folhas exteriores com uma ligação por simetria; os demais rótulos podem gerar repetições por isomorfismo. Combina-se cada marcação com todo núcleo imersível da R103 que produz 13 arcos no total. Exigem-se conectividade sem ciclo, três sumidouros no grafo inteiro e ao menos seis folhas, pois 3L≥14+4. Esses filtros incluem todas as árvores do subcaso.

Nas 36.377 marcações resultantes, o verificador da R24124 encontra um bloco terminal com sete vértices, uma bijeção que preserva cada arco interno em Paley(7), h destinos e capacidade exterior W' satisfazendo W'+⌊25h/7⌋≤19. A média da R24123 garante W' positivos compatíveis com todos os destinos. Um verificador independente recompõe cada testemunha. O tipo com uma unitária simples, duas unitárias duplas e duas componentes de tamanho dois com um destino cada não tem marcações saturadas admissíveis: há até três folhas exteriores, e uma folha no bloco saturado é isolada no núcleo. O núcleo tem quatro arcos em sete vértices e, sendo floresta com três componentes, possui até dois isolados. Assim a árvore teria no máximo cinco folhas.

## Verificação e continuidade

Para reproduzir, na disposição de diretórios das rodadas, use generate.py, passe seu fluxo a assemble.cpp compilado em C++17 com o caminho de 103/forests.tsv como argumento. A saída tem ID de estrutura seguido por 13 arcos. Remova a primeira coluna para alimentar verify.cpp da R24124, depois passe o arquivo com os IDs e o arquivo de certificados a audit.py. Os IDs são os índices das estruturas de t=19 ordenadas lexicograficamente a partir de zero. São 4.665, 1.650, 8.908, 2.774, 3.204, 5.760, 3.032, 556, 1.356, 2.072, 960, 960, 480 e 0 marcações para os IDs 5 a 18. São verificações finitas, complementadas pela prova escrita acima. Quatro lemas aritméticos auxiliares foram compilados em Lean 4.33.1. Fontes: catálogo R103, R140 e R1620 para a redução, R3620 para a colagem, R24123–25 e quadro oficial R4.H2. O alvo principal e R4.H2 geral permanecem pendentes. A próxima faixa t=20 tem 20 perfis residuais entre 2.115 mínimos não triviais.

## Sumner24126.lean

```
import Lean
namespace Sumner24126

theorem light (bad : Fin 7 → Nat)
    (budget : bad 0 + bad 1 + bad 2 + bad 3 + bad 4 + bad 5 + bad 6 ≤ 100) :
    ∃ i, 5 ≤ 19 - bad i := by
  apply Classical.byContradiction
  intro no
  have bound (i : Fin 7) : 15 ≤ bad i := by
    have h : ¬ 5 ≤ 19 - bad i := fun h => no ⟨i,h⟩
    omega
  have := bound 0
  have := bound 1
  have := bound 2
  have := bound 3
  have := bound 4
  have := bound 5
  have := bound 6
  omega

theorem secondPreimage (a b c : Nat) (h : a+b+c ≤ 18) :
    a ≤ 6 ∨ b ≤ 6 ∨ c ≤ 6 := by omega

theorem frequent (p s : Nat) (budget : p+s ≤ 25) (heavy : 12 ≤ p) :
    6 ≤ 19-(25-p) ∧ (2 ≤ s → 8 ≤ 19-(25-p-s)) := by omega

theorem lift (k : Nat) (h : 0 < k) : 1+(2*k-1)=2*k := by omega
#print axioms light
#print axioms secondPreimage
#print axioms frequent
#print axioms lift
end Sumner24126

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
  while(ss>>x>>arrow>>y)arcs.push_back(14*x+y);
  cores.push_back(arcs);
 }
 while(getline(cin,line)){stringstream ss(line);int id,e;ss>>id;vector<int> exterior;while(ss>>e)exterior.push_back(e);
  for(auto &core:cores){if(core.size()+exterior.size()!=13)continue;
   int parent[14],deg[14]={},src=0;for(int i=0;i<14;i++)parent[i]=i;
   auto root=[&](int x){while(parent[x]!=x)x=parent[x];return x;};
   bool tree=true;for(auto group:{&core,&exterior})for(auto a:*group){int x=a/14,y=a%14;
    src|=1<<x;deg[x]++;deg[y]++;int i=root(x),j=root(y);if(i==j)tree=false;parent[i]=j;}
   int leaves=0;for(int d:deg)leaves+=d==1;
   if(!tree||__builtin_popcount(src)!=11||leaves<6)continue;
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
    profiles=sorted({ast.literal_eval(r['(size,ports)']) for r in csv.DictReader(f,delimiter='\t') if r['t']=='19'})
counts=Counter()
for i,shape in enumerate(profiles):
    if len(shape)==7 or shape==((1,1),)*5+((2,2),):continue
    w=[max(1,2*s-2) for s,d in shape]
    assert sum(w)<=8 and sum(a*d for a,(s,d) in zip(w,shape))<=16
    assert sum(d for s,d in shape if d>1)<=4
    assert sum(a for a,(s,d) in zip(w,shape) if d>1)<=5
    assert sum(d for s,d in shape if s>1)<=4 and sum(d for s,d in shape)<=8
    counts[i]=0
for line,cert in zip(open(sys.argv[1]),open(sys.argv[2]),strict=True):
    i,*edges=map(int,line.split())
    E=[divmod(e,14) for e in edges]
    m,h,W,perm=cert.split()
    B=[v for v in range(14) if int(m)>>v&1]
    q=dict(zip(B,map(int,perm),strict=True))
    assert sorted(q.values())==list(range(7))
    for u,v in E:
        if u in B:assert v in B and (q[v]-q[u])%7 in (1,2,4)
    ports={v for u,v in E if u not in B and v in B}
    assert sum(1<<v for v in ports)==int(h)
    comps=[{v} for v in range(14) if v not in B]
    for u,v in E:
        if u not in B and v not in B:
            a,b=(next(g for g in comps if x in g) for x in (u,v))
            assert a is not b
            comps.remove(b);a.update(b)
    w=sum(max(1,2*len(g)-2) for g in comps)
    assert w==int(W) and w+25*len(ports)//7<=19
    counts[i]+=1
print(sorted(counts.items()),sum(counts.values()))
assert len(counts)==14 and sum(counts.values())==36377

```

## generate.py

```
"""Enumerate saturated exterior markings. Output a shared template and compatible core IDs."""
import ast,csv,itertools as it
from pathlib import Path
root=Path(__file__).resolve().parents[1]
profiles=sorted({ast.literal_eval(r['(size,ports)']) for r in csv.DictReader((root/'621-1620/residuals.tsv').open(),delimiter='\t') if r['t']=='19'})
V=set(range(7))
for sid,shape in enumerate(profiles):
    if len(shape)==7 or shape==((1,1),)*5+((2,2),):continue
    singles=shape.count((1,1)); other=[(s,d) for s,d in shape if (s,d)!=(1,1)]
    start=7+singles; choices=[]
    for s,d in other:
        vs=list(range(start,start+s)); start+=s
        # Every 3-vertex tree is a path; reversing its labels interchanges the mixed patterns.
        orientations=[[]] if s==1 else [[(vs[0],vs[1])]] if s==2 else [
            [(vs[0],vs[1]),(vs[1],vs[2])],[(vs[1],vs[0]),(vs[1],vs[2])],[(vs[0],vs[1]),(vs[2],vs[1])]]
        # Two links from a connected component to the same target form a cycle.
        choices.append([(internal+list(zip(src,dst)),set(dst)) for internal in orientations
            for dst in it.combinations(range(7),d) for src in it.product(vs,repeat=d)])
    for groups in it.product(*choices):
        dst=set.union(*(g[1] for g in groups)); missing=sorted(V-dst)
        if len(missing)>singles:continue
        for extra in it.combinations_with_replacement(range(7),singles-len(missing)):
            E=[(7+i,v) for i,v in enumerate(sorted(missing+list(extra)))]+[e for g in groups for e in g[0]]
            print(sid,*[14*x+y for x,y in E])

```
