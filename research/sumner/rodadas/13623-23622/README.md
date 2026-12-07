# R13623–R23622 · Sumner, t=18

**Resultado parcial.** Conserve o enunciado e a indução de R4.H2, com sete pais cobrindo os pares, corte de saída 25 e três sumidouros. O ramo t=18 fecha em toda ordem admissível. R1620 deixava oito dos 2.344 perfis mínimos (12757–12764); todos têm cinco componentes unitárias de grau de ligação um e uma componente de ordem mínima dois com três ligações. R110, R140, R1620, R3620 e R13622 fornecem os casos anteriores, o bloco terminal, a compressão e a colagem. A cobertura neste ramo passa a t≤18. O alvo principal e os demais ramos ficam pendentes.

**Capacidade e levantamento.** Na ordem mínima n=14, a demanda de reservas é 5+max(1,2·2−2)=7. Seis sítios ao todo não podem fornecer sete reservas disjuntas. Há 2(14−7)+5=19 exteriores, dos quais 18 positivos e um de custo zero (compatível com toda cor). Entre os 18 positivos ao menos 11 têm custo um, pois se há a desses, o corte custa ao menos 36−a. Qualquer escolha prévia de seis deles basta em conjunto com o zero. Se a componente maior tem ordem 2+k, a reserva aumenta em 2k e o número de zeros aumenta igualmente. Acrescentamos os 2k zeros à reserva da componente maior e aplicamos a indução original às componentes reais. Isso vale inclusive quando os três arcos de ligação não têm três destinos diferentes: complete a demanda a uma tripla, o que apenas restringe as listas.

**Teste exato de Hall.** Fixe a imersão do bloco em Paley7 e permita os 21 movimentos x↦ax+b, a∈{1,2,4}. Escreva D para a tripla transformada. As duas vagas da componente maior pedem D. As outras cinco vagas pedem cores individuais que podem repetir. Entre os seis sítios de custo um seja f(x) o número que omitem x. Seja m(x) o número de vagas cuja demanda contém x, incluindo as duas maiores quando x∈D. As condições necessárias e suficientes, para um movimento fixo, são

    Σ_{x∈D} f(x) ≤ 5,           f(x)+m(x) ≤ 7 para todo x.

De fato as duas vagas maiores precisam de pelo menos dois candidatos. As vagas que pedem x têm no máximo 7−f(x) vizinhos conjuntos. Reciprocamente, um subconjunto de vagas formado só por vagas maiores passa pela primeira desigualdade. Se contém uma vaga simples de cor x, ou todas as vagas no subconjunto pedem x, ou a interseção de suas demandas é vazia. No primeiro caso os únicos sítios excluídos da união são os que omitem x, e a segunda desigualdade basta. No segundo caso todos os sete sítios pertencem à união. Aplica-se Hall e, depois, a colagem de R3620. Aplique “pedem x” no sentido de que x pertence à demanda, não de que a demanda seja unitária.

**Verificação finita.** 35 triplas vezes 462 multiconjuntos de cinco cores simples = 16.170 demandas rotuladas. A ação afim nas demandas reduz a 774 representantes, conservando todas as 924 distribuições rotuladas das seis omissões. Percorrer todas as simetrias de um representante cobre a sua órbita inteira. Nas 715.176 configurações, pelo menos três e no máximo 21 dos 21 movimentos deram reservas. Elas representam 14.941.080 combinações rotuladas. O verificador C++ reconstrói os grafos bipartidos e usa caminhos aumentantes, sem as duas desigualdades. Suas 15.018.696 decisões coincidiram bit a bit com o teste das desigualdades em Python. A prova escrita passa do censo finito ao caso de ordem arbitrária.

**Contabilidade e reprodução.** Uma leva, R13623–R23622, 4.824 rodadas com 71 configurações e 5.176 com 72. Cada configuração guarda no SQLite os IDs da demanda e do hospedeiro e os 21 bits de validade. Duas hipóteses: seis vagas totais (refutada por capacidade) e seis exteriores de custo um mais um zero (demonstrada neste perfil). A checagem independente repete as mesmas configurações. Rode audit.py com um caminho SQLite novo (Python 3 e NumPy); compile verify.cpp com C++17 -O3 e envie a saída de export.py BANCO ao verificador. O arquivo Lean compila em Lean 4.33.1. A inspeção dos quatro lemas públicos encontra apenas propext, Classical.choice, Quot.sound; common_omission é livre de axiomas. O censo e o teorema do ramo integral seguem em prova escrita com verificação externa.

**Continuidade.** R1620 lista 133 perfis de t=19, em 19 estruturas de componentes e sete vetores de custos. Prioridade alta: começar pela ordem mínima com zero sítios universais; recuperar um sítio de reserva ou construir uma troca de bloco quando Hall falhar. Consultados a ficha de R4.H2, o quadro de notas (última 1648492 antes desta leva), o censo de R1620, o arquivo Sumner3620.lean que reutiliza Mathlib.Combinatorics.Hall.Finite e o resultado de t=17. Sem submissão oficial da conjectura.

## audit.py

```python
"""Hall certificates for two copies of a triple and five singleton demands."""
import itertools as it
import sqlite3
import sys
import numpy as np

moves=[tuple((a*x+b)%7 for x in range(7)) for a in (1,2,4) for b in range(7)]
def orientations(key):
    triple,singles=key
    return [(tuple(sorted(m[x] for x in triple)),tuple(sorted(m[x] for x in singles))) for m in moves]

def audit(path):
    db=sqlite3.connect(path)
    db.executescript("""
      create table t18_hosts(id integer primary key, omitted_colors text);
      create table t18_demands(id integer primary key, triple text, singles text, orbit_size integer);
      create table t18_tests(id integer primary key, round_id integer, demand integer, host integer, valid_moves integer);
    """)
    bags=list(it.combinations_with_replacement(range(7),6))
    freq=np.array([[b.count(x) for x in range(7)] for b in bags])
    db.executemany('insert into t18_hosts values(?,?)',[(j,str(b)) for j,b in enumerate(bags)])
    keys=set(it.product(it.combinations(range(7),3),it.combinations_with_replacement(range(7),5)))
    reps=[]
    while keys:
        k=min(keys);ori=orientations(k);keys.difference_update(ori);reps.append((k,ori))
    total=len(reps)*len(bags)
    tested=fail=labelled=0
    for did,((tr,si),ori) in enumerate(reps):
        mult=len(set(ori));labelled+=mult*len(bags)
        db.execute('insert into t18_demands values(?,?,?,?)',(did,str(tr),str(si),mult))
        masks=np.zeros(len(bags),dtype=np.int32)
        for h,(D,S) in enumerate(ori):
            demand=np.array([2*(x in D)+S.count(x) for x in range(7)])
            ok=(freq[:,D].sum(axis=1)<=5)&((freq+demand<=7).all(axis=1))
            masks|=ok.astype(np.int32)<<h
        fail+=int((masks==0).sum())
        rows=[]
        for j,mask in enumerate(masks):
            rows.append((tested+1,13623+tested*10000//total,did,j,int(mask)))
            tested+=1
        db.executemany('insert into t18_tests values(?,?,?,?,?)',rows)
    db.commit()
    assert labelled==16170*924 and tested==total
    assert db.execute('select count(distinct round_id) from t18_tests').fetchone()==(10000,)
    print(len(reps),len(bags),tested,labelled,fail,db.execute('pragma integrity_check').fetchone())
if __name__=='__main__':audit(sys.argv[1])
```

## export.py

```python
from ast import literal_eval
import sqlite3
import sys
db=sqlite3.connect(sys.argv[1])
hosts={i:bytes(literal_eval(b)) for i,b in db.execute('select * from t18_hosts')}
demands={i:bytes(literal_eval(t)+literal_eval(s)) for i,t,s,_ in db.execute('select * from t18_demands')}
for d,h,m in db.execute('select demand,host,valid_moves from t18_tests order by id'):
    sys.stdout.buffer.write(demands[d]+hosts[h]+m.to_bytes(3,'little'))
```

## verify.cpp

```cpp
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
using Slots = std::array<int, 7>;

// Independent augmenting paths. Each bit of adj[s] denotes a host site.
bool augment(int slot, const Slots& adj, Slots& owner, int& visited) {
    for (int available = adj[slot] & ~visited; available; available &= available-1) {
        int bit = available & -available;
        if (visited & bit) continue;
        visited |= bit;
        int site = __builtin_ctz(static_cast<unsigned>(bit));
        if (owner[site] < 0 || augment(owner[site], adj, owner, visited)) {
            owner[site] = slot;
            return true;
        }
    }
    return false;
}

int main() {
    // Record: 3 target colours, 5 singleton colours, 6 omissions, 3 mask bytes.
    std::array<unsigned char,17> record;
    long long cases = 0;
    size_t bytes;
    while ((bytes=std::fread(record.data(),1,record.size(),stdin))==record.size()) {
        int expected=record[14]+256*record[15]+65536*record[16];
        int actual=0, move=0;
        for(int a: {1,2,4}) for(int b=0;b<7;++b,++move) {
            Slots adj{},owner;
            for(int s=0;s<7;++s) {
                int demand=0;
                int begin=s<2?0:s+1, end=s<2?3:s+2;
                for(int j=begin;j<end;++j) demand |= 1<<((a*record[j]+b)%7);
                adj[s]=1<<6; // the universal zero-cost site
                for(int j=0;j<6;++j)
                    if (!(demand & (1<<record[8+j]))) adj[s]|=1<<j;
            }
            owner.fill(-1);
            bool ok=true;
            for(int s=0;s<7 && ok;++s){int visited=0;ok=augment(s,adj,owner,visited);}
            if(ok) actual |= 1<<move;
        }
        if(actual!=expected || actual==0) return 1;
        ++cases;
    }
    if(bytes || std::ferror(stdin) || cases!=715176) return 2;
    std::cout << cases << " configurations, " << cases*21 << " matchings verified\n";
}
```

## Sumner23622.lean

```lean
import Lean

namespace Sumner23622

/-- Minimum core of five singletons and one component of size 2+k. -/
theorem capacities (k : Nat) :
    5 + (2*(2+k)-2) = 7+2*k ∧ 2*(5+(2+k))+5-18 = 1+2*k := by omega

theorem cheap_sites (a b c d : Nat)
    (sites : a+b+c+d=18) (cut : a+2*b+3*c+4*d=25) : 11 ≤ a := by omega

/-- For a subset J with a singleton request {x}, every cost-one site with
omission different from x is adjacent to that singleton. -/
theorem common_omission {I C : Type} (J : I → Prop) (D : I → C → Prop)
    {i : I} {x y : C} (hi : J i) (simple : ∀ z, D i z ↔ z=x) :
    (∀ j, J j → D j y) ↔ (y=x ∧ ∀ j, J j → D j x) := by
  constructor
  · intro h
    have e := (simple y).mp (h i hi)
    exact ⟨e, e ▸ h⟩
  · rintro ⟨rfl,h⟩
    exact h

/-- Numeric Hall bounds once the common omissions have been classified. -/
theorem subset_hall (j bad : Nat) (jmax : j ≤ 7)
    (cases : (j ≤ 2 ∧ bad ≤ 5) ∨ bad = 0 ∨
      (∃ used omitted : Nat, j ≤ used ∧ bad ≤ omitted ∧ used+omitted ≤ 7)) :
    j ≤ 7-bad := by
  rcases cases with h | h | ⟨u,v,hu,hv,h⟩ <;> omega

#print axioms capacities
#print axioms cheap_sites
#print axioms common_omission
#print axioms subset_hall
end Sumner23622
```
