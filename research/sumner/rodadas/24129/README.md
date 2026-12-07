# R24129 · Os 36 perfis residuais de t=22

Sob as hipóteses oficiais e indutivas do ramo R4.H2 com três sumidouros, sete pais cobrindo os pares e corte de custo 25, todos os perfis de t=22 admitem a colagem em toda ordem admissível. Dos 1.764 perfis mínimos não triviais, a R1620 deixava 36. Todos têm ordem mínima 16 e nove vértices da árvore fora do bloco. São 12 estruturas, cada uma com três vetores de multiplicidades dos custos 1 a 4: (19,3,0,0), (20,1,1,0), (21,0,0,1).

| Tamanhos exteriores | Estruturas | Perfis | Vagas W |
|---|---:|---:|---:|
| Sete unitárias e uma parte de ordem 2 |1|3|9|
| Seis unitárias e uma de ordem 3 |3|9|10|
| Cinco unitárias e duas de ordem 2 |2|6|9|
| Cinco unitárias e uma de ordem 4 |1|3|11|
| Quatro unitárias e partes de ordens 2 e 3 |3|9|10|
| Três unitárias e três partes de ordem 2 |2|6|9|

## Reserva e emparelhamento

Há 23 sítios exteriores no torneio de ordem 30. Exatamente 22 têm custo positivo. O sítio restante tem custo zero e por isso é compatível com qualquer conjunto de cores. Para uma componente de ordem a, cada uma de suas max(1,2a−2) vagas pede as cores dos destinos das suas ligações. Nos 12 tipos há no máximo 11 vagas, até seis vagas com demanda múltipla e até quatro cores na união das demandas múltiplas. Escreva p para a maior frequência de uma cor entre as omissões dos positivos. As frequências somam 25.

Se p≤12, cada vaga simples possui pelo menos 23−12=11 candidatos. Entre as sete translações da imersão em Paley(7), uma incidência de omissão pode prejudicar a união das demandas múltiplas em até quatro translações. A soma dos números de sítios incompatíveis é no máximo 100. Existe uma translação com no máximo 14 incompatíveis; pelo menos nove sítios aceitam conjuntamente todas as demandas múltiplas. Escolha primeiro as até seis vagas múltiplas nesses sítios. As simples podem ser preenchidas sucessivamente, pois há no máximo 11 vagas ao todo.

Se p≥13, seja b o número de ligações das partes não unitárias e s o número de ligações das partes unitárias, incluindo ambas as ligações de uma unitária com demanda dupla. Em cada estrutura s<2(7−b), como se verifica nos 12 tipos. Fora dos destinos das partes não unitárias há ao menos 7−b cores. Alguma dessas cores x ocorre em no máximo uma ligação das unitárias. Transladem-se as cores de modo que x vá à coluna mais omitida. Reserve o sítio universal para a componente unitária que exige x ou, se não houver, para uma unitária qualquer. Atribuir esse sítio satisfaz toda a demanda da unitária, inclusive quando pede duas cores. As outras vagas evitam a coluna dominante. Nas demais colunas restam no máximo 25−p≤12 omissões. Portanto pelo menos 22−12=10 positivos aceitam todas as W−1≤10 vagas restantes. Esta injeção verifica Hall no bloco original.

Em ordem 16+k há os mesmos 22 positivos e 1+2k zeros. Use os positivos e um zero para as capacidades mínimas. Sob a compressão R1620, partes unitárias permanecem unitárias; se uma parte não unitária cresce em kᵢ, precisa de exatamente 2kᵢ reservas adicionais, com as mesmas demandas. Distribua os 2k zeros adicionais entre essas partes. Isso vale inclusive com crescimento simultâneo de três componentes. A colagem em R3620 aplica a hipótese indutiva às componentes reais.

## Validação

audit.py lê os 36 perfis em 621-1620/residuals.tsv e verifica a ordem, os vetores, as cotas de capacidade e a desigualdade das incidências. Para uma conferência independente da escolha de x, percorre os tamanhos possíveis da união das demandas não unitárias e os multiconjuntos das incidências unitárias, usando uma renomeação canônica apenas para a contagem. O argumento no torneio usa uma translação legítima. A memória SQLite guarda cada testemunha por estrutura, cardinalidade e multiconjunto e liga cada perfil ao seu vetor de custos. O arquivo Lean formaliza a cota de média, a cota para coluna dominante, a contagem de universais, a distribuição do crescimento e o princípio da cor rara. Lean 4.33.1; o argumento de emparelhamento e a colagem são prova escrita. Referências consultadas: mapa atual, catálogo e compressão R1620, colagem R3620, R24127–28 e quadro R4.H2. A cobertura passa a t≤22 neste ramo. Em t=23 restam 154 perfis na R1620.

## Sumner24129.lean

```
import Lean
namespace Sumner24129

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


theorem dominant (p : Nat) (hp : 13 ≤ p) : 10 ≤ 22-(25-p) := by omega

theorem universal (k : Nat) : 2*(16+k)-2-7-22 = 1+2*k := by omega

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
#print axioms light
#print axioms dominant
#print axioms universal
#print axioms lift
#print axioms rare
end Sumner24129

```

## audit.py

```
"""Verify every residual row and produce witnesses for the dominant-column case."""
import ast
import csv
import itertools
from pathlib import Path

def residuals():
    path = Path(__file__).resolve().parents[1] / '621-1620/residuals.tsv'
    with path.open() as stream:
        for row in csv.DictReader(stream, delimiter='\t'):
            if row['t'] == '22':
                assert int(row['n']) == 16
                yield int(row['index']), ast.literal_eval(row['(size,ports)']), ast.literal_eval(row['cost_counts'])

def witnesses(shape):
    singletons = sum(d for a, d in shape if a == 1)
    max_union = sum(d for a, d in shape if a > 1)
    assert singletons < 2*(7-max_union)
    # Only cardinality matters for this pigeonhole calculation. Physical movements
    # in the proof are translations, used after the spare color has been chosen.
    for h in range(1, max_union + 1):
        for demands in itertools.combinations_with_replacement(range(7), singletons):
            x = min(range(h,7), key=demands.count)
            assert demands.count(x) <= 1
            yield h, demands, x

def check():
    rows = list(residuals())
    shapes = sorted({s for _, s, _ in rows})
    assert len(rows) == 36 and len(shapes) == 12
    for shape in shapes:
        costs = {v for _,s,v in rows if s == shape}
        assert len(costs) == 3
        for v in costs:
            assert sum(v) == 22 and sum(i*n for i,n in enumerate(v,1)) == 25
        assert sum(a for a,d in shape)==9
        assert sum(max(1, 2*a-2) for a,d in shape)<=11
        assert sum(max(1, 2*a-2) for a,d in shape if d>1)<=6
        assert sum(d for a,d in shape if d>1)<=4
        print(shape, sum(1 for _ in witnesses(shape)))
if __name__=='__main__':
    check()

```
