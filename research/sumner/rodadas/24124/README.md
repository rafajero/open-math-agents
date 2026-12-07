# R24124 · Sete componentes unitárias em t=19

Sob as hipóteses oficiais e indutivas de R4.H2, três sumidouros, sete pais cobrindo pares e corte de custo 25, fecham-se as quatro estruturas mínimas de t=19 cujo complemento consiste em sete vértices isolados. Cada estrutura representa sete distribuições de custos de R1620. Como a compressão nunca leva uma parte não unitária até um, sete partes unitárias fixam a ordem em 14. As 15 estruturas restantes estão fora deste resultado.

Cada coluna registra a quantidade dos 19 sítios que omitem a cor. A soma das sete colunas vale 25. Para sete demandas simples com destinos repetidos, translade uma cor ausente até a coluna máxima. Qualquer outra coluna tem no máximo 12 omissões, pois duas colunas com pelo menos 13 excederiam 25. Há sete candidatos por demanda; a escolha sucessiva dá uma injeção. Os destinos todos distintos já estão em R24123.

Nos três tipos vizinhos existem, respectivamente, uma demanda dupla, uma tripla ou duas duplas. Se a maior coluna tem no máximo 12 omissões, toda demanda simples tem sete candidatos em qualquer translação. A união das demandas múltiplas tem até quatro cores. Somando as incompatibilidades nas sete translações, obtemos no máximo 4·25 incidências; alguma translação tem no máximo 14 sítios incompatíveis. Reserve primeiro os sítios distintos das demandas múltiplas entre os pelo menos cinco compatíveis com todas elas, depois complete as simples sucessivamente. Se a maior coluna tem pelo menos 13 e falta uma cor nas demandas, translade a cor ausente à máxima: fora dela restam no máximo 12 omissões no total, e pelo menos sete sítios aceitam todas as demandas.

Obstrução do critério do bloco fixo: com as sete cores exigidas, 13 sítios omitindo apenas a cor 0 e seis omitindo 0 e 1 dão custo 25 e uma vaga sem candidato para cada translação. É uma obstrução no modelo de listas. Para toda árvore admissível nessa situação, o censo escolhe outro bloco. Parte-se das florestas da R103 imersíveis em Paley(7) com três sumidouros, pois as fontes externas apontam para o bloco terminal. As demandas múltiplas são subconjuntos de destinos distintos; as simples cobrem os destinos restantes, com repetições livres até completar sete vértices exteriores. Eliminam-se os grafos desconexos: com 14 vértices e 13 arestas, os conexos são árvores. A ordenação das demandas iguais remove apenas permutações exteriores. Não se exige unicidade por isomorfismo. Para cada entrada verificam-se a terminalidade do novo bloco, sua imersão por permutação, o conjunto de h destinos e a capacidade W das componentes exteriores. Em todos vale W+⌊25h/7⌋≤19. A média da R24123 fornece sítios distintos e a colagem da R3620 aplica a indução.

Verificação externa: 3192 marcações com uma dupla, 3444 com uma tripla e 16359 com duas duplas. Gerador Python, busca C++17 e verificação direta independente dos certificados. Dois lemas auxiliares compilados em Lean 4.33.1 (cota da segunda coluna e emparelhamento guloso). A enumeração, a ligação ao catálogo e a colagem são prova escrita assistida por computador. Fontes consultadas: quadros e fichas disponíveis do alvo e R4.H2, catálogo R103, redução R1620, colagem R3620 e R24123. Próxima meta: cinco unitárias e uma parte de ordem dois, começando por uma demanda dupla na parte maior; haverá duas vagas para a mesma demanda.

## generate.py

```python
import csv,itertools as it
from pathlib import Path
V=set(range(7))
for edges,emb,_ in list(csv.reader((Path(__file__).resolve().parents[1]/'103/forests.tsv').open(),delimiter='\t'))[1:]:
 if not emb.strip():continue
 E=[tuple(map(int,s.split('>'))) for s in edges.split()]
 if len({x for x,y in E})!=4:continue
 for sizes in [(2,), (3,), (2,2)]:
  if len(E)+sum(sizes)+7-len(sizes)!=13:continue
  for hubs in it.product(*(it.combinations(range(7),k) for k in sizes)):
   if len(hubs)==2 and hubs[0]>hubs[1]:continue
   H=set().union(*hubs);missing=sorted(V-H)
   for extra in it.combinations_with_replacement(range(7),7-len(sizes)-len(missing)):
    ports=list(hubs)+[(i,) for i in sorted(missing+list(extra))]
    A=E+[(7+j,i) for j,L in enumerate(ports) for i in L]
    seen={0}
    for _ in range(14):
     for x,y in A:
      if x in seen or y in seen:seen.update((x,y))
    if len(seen)==14:print(' '.join(str(14*x+y) for x,y in A))

```

## verify.cpp

```cpp
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int main(){
 vector<int> blocks;
 for(int b=0;b<16384;b++)if(__builtin_popcount(b)==7)blocks.push_back(b);
 array<int,13> code;
 while(cin>>code[0]){
  for(int j=1;j<13;j++)cin>>code[j];
  int out[14]={},adj[14]={};
  for(int e:code){int x=e/14,y=e%14;out[x]|=1<<y;adj[x]|=1<<y;adj[y]|=1<<x;}
  bool found=false;
  for(int b:blocks){
   int c=16383^b,ports=0;bool terminal=true;
   for(int x=0;x<14;x++)if((b>>x)&1){if(out[x]&c){terminal=false;break;}}else ports|=out[x]&b;
   if(!terminal)continue;
   int w=0,left=c;
   while(left){int seen=0,front=left&-left;
    while(front){int v=__builtin_ctz(front);front&=front-1;seen|=1<<v;front|=adj[v]&c&~seen;}
    left&=~seen;w+=max(1,2*__builtin_popcount(seen)-2);}
   if(w+25*__builtin_popcount(ports)/7>19)continue;
   array<int,7> q={0,1,2,3,4,5,6};int pos[14]={},j=0;
   for(int x=0;x<14;x++)if((b>>x)&1)pos[x]=j++;
   do{bool ok=true;
    for(int e:code)if(b&(1<<(e/14))){int diff=(q[pos[e%14]]-q[pos[e/14]]+7)%7;if((22&(1<<diff))==0){ok=false;break;}}
    if(ok){cout<<b<<" "<<ports<<" "<<w<<" ";for(int v:q)cout<<v;cout<<"\n";found=true;break;}
   }while(next_permutation(q.begin()+1,q.end())); // translation normalizes q[0]=0
   if(found)break;
  }
  if(!found)cout<<"FAIL\n";
 }
}

```

## Sumner24124.lean

```lean
import Lean
namespace Sumner24124

private theorem subsetLength {a b : List Nat} (nd : a.Nodup)
    (sub : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have hx := sub x (by simp)
    have ht := ih (b := b.erase x) tail (by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).2 (sub y (by simp [hy])))
    rw [List.length_erase_of_mem hx] at ht
    have pos : 0 < b.length := List.length_pos_of_mem hx
    simp
    omega

inductive Matching : List (List Nat) → List Nat → Prop
  | nil : Matching [] []
  | cons {d ds x xs} : x ∈ d → x ∉ xs → Matching ds xs → Matching (d::ds) (x::xs)

theorem matchSeven (ds : List (List Nat)) (cap : ds.length ≤ 7)
    (lists : ∀ d ∈ ds, d.Nodup ∧ 7 ≤ d.length) :
    ∃ xs, Matching ds xs ∧ xs.length = ds.length := by
  induction ds with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons d t ih =>
    obtain ⟨xs, m, size⟩ := ih (by simp at cap; omega)
      (fun e he => lists e (by simp [he]))
    obtain ⟨nd, lower⟩ := lists d (by simp)
    have fresh : ∃ x ∈ d, x ∉ xs := by
      apply Classical.byContradiction
      intro h
      have sub : ∀ x ∈ d, x ∈ xs := by
        intro x hx
        exact Classical.byContradiction (fun hn => h ⟨x,hx,hn⟩)
      have := subsetLength nd sub
      simp at cap
      omega
    obtain ⟨x,hx,free⟩ := fresh
    exact ⟨x::xs,.cons hx free m,by simp [size]⟩

theorem spareColor (most other : Nat) (rank : other ≤ most)
    (budget : most + other ≤ 25) : 7 ≤ 19-other := by omega

#print axioms spareColor
#print axioms matchSeven
end Sumner24124

```
