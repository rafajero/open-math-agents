# R24131 · Fechamento de t=24

Sob as hipóteses oficiais e indutivas do ramo R4.H2 de Sumner com três sumidouros, sete pais cobrindo pares e corte de custo 25, a R1620 deixava 32 perfis residuais em 799 perfis mínimos não triviais de t=24. Cada perfil tem estrutura distinta e o mesmo vetor de custos (23,1,0,0). As partições exteriores e suas quantidades são:

| Unitárias | Partes maiores | Perfis |
|---:|---|---:|
|8|2|1|
|7|3|3|
|6|2+2|2|
|6|4|4|
|5|2+3|6|
|5|5|1|
|4|2+2+2|2|
|4|2+4|3|
|4|3+3|2|
|3|2+2+3|4|
|2|2+2+2+2|2|
|0|2+2+2+2+2|2|

Todos têm ordem mínima 17. No torneio de ordem 32 há 25 sítios fora do bloco de sete. Os 24 positivos deixam exatamente um universal. Em ordem 17+k há 1+2k universais. A compressão R1620 conserva as ligações das componentes, faz crescer somente as partes não unitárias e acrescenta 2kᵢ vagas à parte que cresce em kᵢ. Cada vaga da parte mínima de ordem a pede todas as suas cores; a capacidade mínima é max(1,2a−2). O emparelhamento dessas reservas e a hipótese indutiva nas componentes reais permitem a colagem da R3620.

## Hall no bloco original

Nos 32 perfis há no máximo 13 vagas no total, até onze vagas de demanda múltipla e no máximo quatro cores na união dessas demandas. Seja p a frequência máxima de uma cor nas 25 incidências de omissão. Para p≤12, cada demanda simples tem ao menos 25−12=13 candidatos. Somando sobre as sete translações do bloco de Paley, as 25 omissões prejudicam a união das demandas múltiplas em no máximo 100 pares de omissão e translação. Em alguma translação ao menos 25−⌊100/7⌋=11 sítios aceitam todas essas vagas. Aloque primeiro as múltiplas e complete as simples por escolha sucessiva.

Para p≥13, basta inicialmente uma cor x que ocorra em no máximo uma vaga, contadas com as multiplicidades de capacidade. Transladem-se as cores levando x à coluna dominante. Reserve o universal para a vaga que exige x ou qualquer vaga se x estiver ausente. Todos os outros pedidos evitam a coluna dominante. Entre os 24 positivos, ao menos 24−(25−p)≥12 aceitam conjuntamente todas as demandas restantes, em número de no máximo 12. Essa construção também funciona quando a vaga retirada pertence a uma reserva de várias vagas.

Em 23 estruturas a cor rara existe sempre: sendo s o número de ligações das partes unitárias e b o número de ligações das não unitárias, temos s<2(7−b). Fora dos destinos não unitários, alguma cor ocorre em no máximo uma ligação unitária e portanto em no máximo uma vaga. Nos casos já resolvidos no bloco original, basta devolver os 2k universais adicionais conforme os crescimentos.

## As outras nove estruturas

Os índices 0,4,5,17,18,28,29,30,31 (base zero na ordem lexicográfica das estruturas) não satisfazem aquela desigualdade estrita. Em cada um só há partes de tamanho um ou dois; toda unitária exige uma cor. Há dez vagas e a soma dos números de ligações ponderados pelas capacidades é 14. Se não há cor com no máximo uma ocorrência nas vagas, cada uma das sete cores ocorre exatamente duas vezes. As ligações da mesma componente têm destinos distintos por aciclicidade. Logo os destinos das partes de tamanho dois são todos distintos entre si e nenhum deles é destino de uma unitária. Cada outra cor recebe exatamente duas folhas unitárias. Isto determina o caso restante sem testar distribuições arbitrárias de omissões.

Para k≥1 há ao menos três universais. Escolha uma parte que de fato cresceu e uma cor x fora de seus destinos (são no máximo três). Leve x à coluna dominante e preencha com dois universais as duas vagas mínimas que a exigem. Das dez vagas mínimas, restam oito para sítios positivos. Acrescente uma vaga positiva à parte escolhida: as nove demandas evitam x e há pelo menos 12 positivos compatíveis com todas. Sobram 2k−1 universais. Dê à parte escolhida 2kᵢ−1 deles e às demais as suas cotas integrais. O sítio positivo suplementar repõe a unidade exata. Isso inclui crescimento simultâneo, mesmo que outras partes que receberam universais já na reserva mínima também cresçam.

Em ordem 17 há um único universal. No modelo de listas é possível que os 24 positivos omitam a mesma cor (um deles omite ainda uma segunda). Na configuração de duas ocorrências por cor, qualquer translação pode então exigir dois universais no bloco fixo. Para esse caso o gerador percorre as florestas imersíveis do catálogo exaustivo R103, os destinos disjuntos e os emissores das partes de tamanho dois (orientadas por nomeação dos extremos), completando os pares de folhas unitárias. A montagem conserva cada árvore de ordem 17 com três sumidouros e pelo menos sete folhas, como requer 3L≥21. Todos os blocos iniciais são terminais. Os filtros permitem incluir marcações adicionais; não há suposição de unicidade por isomorfismo.

Obtivemos, na ordem dos nove índices acima, 861, 3.444, 8.088, 8.604, 16.296, 8.136, 12.432, 960 e 1.920 marcações, total 60.741. Para cada uma há um novo bloco terminal com sete vértices, bijeção compatível com os arcos de Paley(7) e capacidade W' com W'+⌊25h/7⌋≤25, onde h é o número de destinos distintos na sua fronteira. A média das translações garante W' candidatos simultâneos entre os 25 sítios, incluindo o universal. Um segundo verificador reconstruiu os dois cortes, as componentes, as multiplicidades exatamente dois, os arcos e as capacidades a partir de cada testemunha. A colagem conclui.

## Reprodução e tipo de evidência

Na organização das rodadas, execute generate.py | assemble (C++17, catálogo 103/forests.tsv como argumento). Guarde a saída com o índice; retire a primeira coluna para alimentar verify (C++17). Passe a saída da montagem e a do verificador a audit.py. Cada arco é 17x+y. No SQLite a chave de cada certificado conserva o índice e todos os arcos; as outras colunas guardam o novo bloco, os destinos, a capacidade e a permutação.

Prova escrita assistida por verificação finita. Sete lemas auxiliares compilados em Lean 4.33.1 e inspecionados com #print axioms. O censo e a colagem completa estão fora do Lean. Consultados o quadro de R4.H2, R103, R1620, R3620, R24129 e R24130. A cobertura passa a t≤24 neste ramo. A última faixa possível no corte 25 é t=25 (136 residuais); a conjectura principal e R4.H2 integral seguem em aberto.

## Sumner24131.lean

```
import Lean
namespace Sumner24131

theorem light (bad : Fin 7 → Nat)
    (budget : bad 0 + bad 1 + bad 2 + bad 3 + bad 4 + bad 5 + bad 6 ≤ 100) :
    ∃ i, 11 ≤ 25 - bad i := by
  apply Classical.byContradiction
  intro no
  have bound (i : Fin 7) : 15 ≤ bad i := by
    have h : ¬ 11 ≤ 25 - bad i := fun h => no ⟨i,h⟩
    omega
  have := bound 0
  have := bound 1
  have := bound 2
  have := bound 3
  have := bound 4
  have := bound 5
  have := bound 6
  omega


theorem dominant (p : Nat) (hp : 13 ≤ p) : 12 ≤ 24-(25-p) := by omega

theorem universal (k : Nat) : 2*(17+k)-2-7-24 = 1+2*k := by omega

theorem lift (a b c : Nat) :
    1 + 2*(a+b+c) = 1 + 2*a + 2*b + 2*c := by omega

theorem rare (f : List Nat) (cap : f.sum < 2*f.length) :
    ∃ n ∈ f, n ≤ 1 := by
  induction f with
  | nil => simp at cap
  | cons a t ih =>
    by_cases ha : a ≤ 1
    · exact ⟨a, by simp, ha⟩
    · simp [List.sum_cons, Nat.mul_add] at cap
      obtain ⟨n,hn,h⟩ := ih (by omega)
      exact ⟨n,by simp [hn],h⟩
theorem twoZeros (k : Nat) (hk : 0 < k) : (1+2*k)-2 = 2*k-1 ∧ 1+(2*k-1)=2*k := by omega

theorem uniformTwo (f : List Nat) (floor : ∀ x ∈ f, 2 ≤ x)
    (budget : f.sum ≤ 2*f.length) : ∀ x ∈ f, x = 2 := by
  induction f with
  | nil => simp
  | cons a t ih =>
    have ha := floor a (by simp)
    have ht : ∀ x ∈ t, 2 ≤ x := fun x hx => floor x (by simp [hx])
    have lb : 2*t.length ≤ t.sum := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨y,hy,h⟩ := rare t (by omega)
      have := ht y hy
      omega
    simp [Nat.mul_add] at budget
    intro x hx
    rcases List.mem_cons.mp hx with e|e
    · omega
    · exact ih ht (by omega) x e
#print axioms uniformTwo
#print axioms twoZeros
#print axioms light
#print axioms dominant
#print axioms universal
#print axioms lift
#print axioms rare
end Sumner24131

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
 vector<vector<int>> cores[17];
 while(getline(file,line)){auto t=line.find('\t');auto u=line.find('\t',t+1);if(u==t+1)continue;
  stringstream ss(line.substr(0,t));int x,y;char arrow;vector<int> arcs;
  while(ss>>x>>arrow>>y)arcs.push_back(17*x+y);
  cores[arcs.size()].push_back(arcs);
 }
 while(getline(cin,line)){stringstream ss(line);int id,e;ss>>id;vector<int> exterior;while(ss>>e)exterior.push_back(e);
  for(auto &core:cores[16-exterior.size()]){if(core.size()+exterior.size()!=16)continue;
   int parent[17],deg[17]={},src=0;for(int i=0;i<17;i++)parent[i]=i;
   auto root=[&](int x){while(parent[x]!=x)x=parent[x];return x;};
   bool tree=true;for(auto group:{&core,&exterior})for(auto a:*group){int x=a/17,y=a%17;
    src|=1<<x;deg[x]++;deg[y]++;int i=root(x),j=root(y);if(i==j)tree=false;parent[i]=j;}
   int leaves=0;for(int d:deg)leaves+=d==1;
   if(!tree||__builtin_popcount(src)!=14||leaves<7)continue;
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
    profiles=sorted({ast.literal_eval(r['(size,ports)']) for r in csv.DictReader(f,delimiter='\t') if r['t']=='24'})
counts=Counter()
for i,shape in enumerate(profiles):
    assert sum(a for a,d in shape)==10
    w=[max(1,2*s-2) for s,d in shape]
    assert sum(w)<=13
    assert sum(d for s,d in shape if d>1)<=4
    assert sum(a for a,(s,d) in zip(w,shape) if d>1)<=11
    if sum(d for a,d in shape if a==1)>=2*(7-sum(d for a,d in shape if a>1)):
        assert sum(w)==10 and all(a==2 or (a,d)==(1,1) for a,d in shape)
        assert sum(v*d for v,(a,d) in zip(w,shape))==14
    counts[i]=0
for line,cert in zip(open(sys.argv[1]),open(sys.argv[2]),strict=True):
    i,*edges=map(int,line.split())
    E=[divmod(e,17) for e in edges]
    orig=set(range(7))
    assert len(E)==16 and len(set(E))==16 and len({x for x,y in E})==14
    assert all(y in orig for x,y in E if x in orig)
    degrees=Counter(v for e in E for v in e)
    assert len(degrees)==17 and sum(n==1 for n in degrees.values())>=7
    tree=[{v} for v in range(17)]
    ext=[{v} for v in range(7,17)]
    for x,y in E:
        for groups in ([tree, ext] if min(x,y)>=7 else [tree]):
            a,b=(next(g for g in groups if v in g) for v in (x,y))
            assert a is not b
            groups.remove(b);a.update(b)
    assert len(tree)==1
    assert {y for x,y in E if x>=7 and y<7}==orig
    assert tuple(sorted((len(g),sum(x in g and y<7 for x,y in E)) for g in ext))==profiles[i]
    freq=Counter()
    for g in ext:
        for x,y in E:
            if x in g and y<7:freq[y]+=max(1,2*len(g)-2)
    assert sorted(freq.values())==[2]*7
    m,h,W,perm=cert.split()
    B=[v for v in range(17) if int(m)>>v&1]
    q=dict(zip(B,map(int,perm),strict=True))
    assert sorted(q.values())==list(range(7))
    for u,v in E:
        if u in B:assert v in B and (q[v]-q[u])%7 in (1,2,4)
    ports={v for u,v in E if u not in B and v in B}
    assert sum(1<<v for v in ports)==int(h)
    comps=[{v} for v in range(17) if v not in B]
    for u,v in E:
        if u not in B and v not in B:
            a,b=(next(g for g in comps if x in g) for x in (u,v))
            assert a is not b
            comps.remove(b);a.update(b)
    w=sum(max(1,2*len(g)-2) for g in comps)
    assert w==int(W) and w+25*len(ports)//7<=25
    counts[i]+=1
print(sorted(counts.items()),sum(counts.values()))
assert len(counts)==32 and sum(counts.values())==60741 and sum(v>0 for v in counts.values())==9

```

## generate.py

```
"""Enumerate saturated exterior markings. Output a shared template and compatible core IDs."""
import ast,csv,itertools as it
from pathlib import Path
root=Path(__file__).resolve().parents[1]
profiles=sorted({ast.literal_eval(r['(size,ports)']) for r in csv.DictReader((root/'621-1620/residuals.tsv').open(),delimiter='\t') if r['t']=='24'})
V=set(range(7))
for sid,shape in enumerate(profiles):
    if sum(d for a,d in shape if a==1)<2*(7-sum(d for a,d in shape if a>1)):
        continue
    assert all(a==2 or (a,d)==(1,1) for a,d in shape)
    singles=shape.count((1,1))
    options=[]
    for j,(_,d) in enumerate(shape[singles:]):
        v=7+singles+2*j
        options.append([(frozenset(dst), [(v,v+1)]+list(zip(src,dst)))
                        for dst in it.combinations(range(7),d)
                        for src in it.product((v,v+1),repeat=d)])
    def extend(j,used,arcs):
        if j==len(options):
            leaves=sorted(list(V-used)*2)
            assert len(leaves)==singles
            E=arcs+[(7+k,x) for k,x in enumerate(leaves)]
            print(sid,*[17*x+y for x,y in E])
            return
        for dest,more in options[j]:
            if not used & dest:
                extend(j+1,used|dest,arcs+more)
    extend(0,frozenset(),[])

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
 for(int b=0;b<131072;b++)if(__builtin_popcount(b)==7)blocks.push_back(b);
 array<int,16> code;
 while(cin>>code[0]){
  for(int j=1;j<16;j++)cin>>code[j];
  int out[17]={},adj[17]={};
  for(int e:code){int x=e/17,y=e%17;out[x]|=1<<y;adj[x]|=1<<y;adj[y]|=1<<x;}
  bool found=false;
  for(int b:blocks){
   int c=131071^b,ports=0;bool terminal=true;
   for(int x=0;x<17;x++)if((b>>x)&1){if(out[x]&c){terminal=false;break;}}else ports|=out[x]&b;
   if(!terminal)continue;
   int w=0,left=c;
   while(left){int seen=0,front=left&-left;
    while(front){int v=__builtin_ctz(front);front&=front-1;seen|=1<<v;front|=adj[v]&c&~seen;}
    left&=~seen;w+=max(1,2*__builtin_popcount(seen)-2);}
   if(w+25*__builtin_popcount(ports)/7>25)continue;
   array<int,7> q={0,1,2,3,4,5,6};int pos[17]={},j=0;
   for(int x=0;x<17;x++)if((b>>x)&1)pos[x]=j++;
   do{bool ok=true;
    for(int e:code)if(b&(1<<(e/17))){int diff=(q[pos[e%17]]-q[pos[e/17]]+7)%7;if((22&(1<<diff))==0){ok=false;break;}}
    if(ok){cout<<b<<" "<<ports<<" "<<w<<" ";for(int v:q)cout<<v;cout<<"\n";found=true;break;}
   }while(next_permutation(q.begin()+1,q.end())); // translation normalizes q[0]=0
   if(found)break;
  }
  if(!found)cout<<"FAIL\n";
 }
}

```
