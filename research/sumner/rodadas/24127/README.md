# R24127 · Os vinte perfis residuais de t=20

Nas hipóteses oficiais e indutivas de R4.H2, no ramo com três sumidouros, sete pais cobrindo os pares e corte de saída 25, os 20 perfis residuais de t=20 admitem reservas no bloco original em todas as ordens admissíveis. A R1620 já cobria 2.095 dos 2.115 perfis mínimos não triviais. Os IDs novos são 17160–17169, 17200–17204 e 17450–17454.

## Estruturas e capacidades

Cada componente de ordem a exige max(1,2a−2) vagas distintas, cada uma compatível com todas as suas ligações. Em cada linha as componentes unitárias têm um único destino cada; as demais aparecem como (ordem, número de ligações). Cada linha comporta os mesmos cinco vetores de custos positivos. Na ordem mínima 15 há 21 sítios exteriores do torneio: 20 positivos e um de custo zero, compatível com qualquer demanda. O total de omissões é 25.

|Unitárias|Outras componentes|Vagas totais|Vagas com mais de uma cor, no máximo|Destinos das não unitárias, no máximo|
|---:|---|---:|---:|---:|
|4|(2,1) e (2,3)|8|2|4|
|4|(2,2) e (2,2)|8|4|4|
|5|(3,3)|9|4|3|
|6|(2,3)|8|2|3|

## Demonstração

Seja p a maior frequência de uma cor entre as omissões dos 20 positivos. Para p≤12, cada vaga com demanda de uma cor tem pelo menos 21−12=9 candidatos. A união das demandas de mais de uma cor usa no máximo quatro cores. Nas sete translações da imersão do bloco em Paley(7), cada incidência de omissão pode atingir essa união em até quatro translações. Logo a soma dos números de sítios incompatíveis é no máximo 4·25=100. Há uma translação com no máximo 14 incompatíveis; pelo menos sete sítios aceitam todas essas demandas. Atribua primeiro as até quatro vagas de demanda múltipla e em seguida as simples. Como W≤9 e cada lista simples tem pelo menos nove candidatos, toda escolha pode ser completada sucessivamente.

Se p≥13, escolha uma cor x fora da união dos destinos das componentes não unitárias e presente em no máximo uma unitária. Nas duas primeiras linhas há ao menos três cores fora da união e só quatro incidências das unitárias; nas outras duas há ao menos quatro cores fora e cinco ou seis incidências. Em todos os casos a existência de x segue do princípio das gavetas. Transladem-se todas as cores de modo que x vá à coluna de frequência p. Reserve o sítio zero para a unitária que exigia x; se não houver tal unitária, escolha uma arbitrariamente. Todas as W−1≤8 vagas restantes evitam a coluna dominante. Fora dela há no máximo 25−p≤12 incidências de omissão; logo pelo menos 20−12=8 sítios positivos aceitam simultaneamente todas as demandas restantes. Distribua-os injetivamente. Nos dois regimes construímos reservas disjuntas e portanto verificamos a condição de Hall.

Em ordem 15+k use os 20 positivos e um dos zeros para resolver as capacidades mínimas exatamente como acima. Sobram 2k zeros. Se uma componente cresce em kᵢ vértices sob a compressão R1620, a sua capacidade real cresce em 2kᵢ. Distribuir os zeros segundo esses crescimentos mantém as reservas disjuntas e satisfaz as mesmas ligações. A colagem aplica a indução R4.H2 nas componentes reais como na R3620. A prova não supõe que o perfil comprimido seja uma árvore realizável.

## Validação e continuidade

O verificador confere os IDs e os cinco vetores em cada estrutura no catálogo da R1620 e testa a escolha de x em 5.838 configurações de cardinalidade da união e multiconjunto das demandas simples, incluindo configurações possivelmente irrealizáveis. A normalização de nomes nesse teste verifica só o princípio das gavetas; o movimento da imersão utilizado na prova é uma translação. O emparelhamento por listas generaliza matchSeven da R24124; light adapta a média da R24126. Quatro lemas auxiliares compilados com Lean 4.33.1 e inspecionados com #print axioms. A ligação entre as hipóteses do ramo e as listas, a dupla contagem e a colagem são prova escrita. Consultados o mapa corrente, R1620, R3620, R24124–26 e o quadro oficial de R4.H2. Próxima faixa: 160 perfis residuais de t=21; recalcular a disponibilidade de sítios universais antes de transportar o argumento.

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
            if row['t'] == '20':
                yield int(row['index']), ast.literal_eval(row['(size,ports)']), ast.literal_eval(row['cost_counts'])

def witnesses(shape):
    singletons = sum(a == 1 for a, d in shape)
    assert all(d == 1 for a, d in shape if a == 1)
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
    assert len(rows) == 20 and len(shapes) == 4
    for shape in shapes:
        costs = {v for _,s,v in rows if s == shape}
        assert len(costs) == 5
        for v in costs:
            assert sum(v) == 20 and sum(i*n for i,n in enumerate(v,1)) == 25
        assert sum(a for a,d in shape)==8
        assert sum(max(1, 2*a-2) for a,d in shape)<=9
        assert sum(max(1, 2*a-2) for a,d in shape if d>1)<=4
        assert sum(d for a,d in shape if d>1)<=4
        print(shape, sum(1 for _ in witnesses(shape)))
if __name__=='__main__':
    check()

```

## Sumner24127.lean

```
import Lean
namespace Sumner24127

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

theorem matchBound (n : Nat) (ds : List (List Nat)) (cap : ds.length ≤ n)
    (lists : ∀ d ∈ ds, d.Nodup ∧ n ≤ d.length) :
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


theorem dominant (p : Nat) (hp : 13 ≤ p) : 8 ≤ 20-(25-p) := by omega

theorem lift (k₁ k₂ : Nat) : (2*k₁ + 2*k₂) + 1 = 1 + 2*(k₁+k₂) := by omega

#print axioms matchBound
#print axioms light
#print axioms dominant
#print axioms lift
end Sumner24127

```
