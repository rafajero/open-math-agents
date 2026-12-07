# R24125 · Duas reservas e cinco unitárias

No ramo indutivo R4.H2, três sumidouros, sete pais cobrindo pares e custo do corte 25, tome t=19 e o perfil mínimo de cinco componentes unitárias com uma ligação cada e uma componente de ordem dois com duas ligações. Os dois destinos da maior formam um conjunto D com no máximo duas cores. Queremos duas reservas distintas compatíveis com todo D; para a colagem indutiva, uma componente de ordem 2+k precisa de 2+2k reservas. Há 19 sítios positivos e, nessa ordem, 2k zeros adicionais. As reservas precisam ser compatíveis com os destinos; o arco interno da componente de ordem dois pode ser orientado por escolha da bijeção nas duas reservas, qualquer que seja o arco do torneio.

Some as incidências incompatíveis com D nas sete translações da cópia de Paley(7). Cada omissão de cor participa de no máximo duas translações, portanto a soma dos números de sítios incompatíveis é no máximo 50. Escolha uma translação com no máximo sete incompatíveis: há pelo menos 12 candidatos simultâneos para a maior. Se cada coluna tem no máximo 12 omissões, cada unitária tem sete candidatos; escolhidos quaisquer dois dos 12, cada uma ainda tem cinco. Isso implica Hall para as cinco listas, inclusive se coincidirem. Em ordem superior, acrescente os 2k zeros à componente maior.

Se uma coluna tem ao menos 13 omissões, as demais somam no máximo 12. Faltando uma cor na fronteira, translade a cor ausente à coluna dominante: pelo menos sete sítios aceitam todas as exigências e a mesma colagem vale. Se as sete cores são exigidas, cada uma aparece em uma única ligação e os destinos da maior são distintos. Para k≥1, envie a cor de uma das cinco unitárias para a coluna dominante e ponha um zero nessa unitária. Entre os pelo menos sete positivos que aceitam todas as outras cores, reserve quatro para as demais unitárias e três para a maior. Os 2k−1 zeros restantes completam exatamente 2+2k. Assim o levantamento não depende de transportar um bloco escolhido em ordem 14.

Em ordem 14, o bloco fixo pode falhar no modelo de listas: treze sítios omitem só 0 e seis omitem 0 e 1. Cada translação exige 0 em alguma vaga. Para o caso saturado, enumere no catálogo exaustivo R103 todas as florestas imersíveis do bloco com cinco arcos (13 menos sete fronteiriços e um interno exterior). Nomeie a aresta exterior 7→8. Escolha dois destinos distintos para suas ligações e, independentemente, o extremo emissor de cada uma; as cinco unitárias apontam para os outros cinco destinos. Retenha as árvores conexas com três sumidouros, contando os 14 vértices. Isso inclui as possibilidades de ambas as ligações partirem do mesmo extremo e de partirem de extremos diferentes. Para cada uma das 1.634 marcações, o verificador da R24124 encontra um bloco terminal de sete, uma imersão e valores de h (destinos distintos) e W (capacidade total) com W+⌊25h/7⌋≤19. O lema de translação da R24123 fornece ao novo bloco todas as reservas. Um verificador Python independente recalculou a terminalidade, cada arco, os destinos e as capacidades de todas as testemunhas.

Sete novos perfis de custos fechados, total 35/133. Prova escrita assistida por censo finito e três lemas aritméticos Lean 4.33.1; enunciado completo de R4.H2 segue aberto. Reproduzir com generate.py junto ao catálogo 103/forests.tsv, seguido do verificador C++17 de R24124. Fontes: R103, redução R1620, colagem R3620, R24123 e R24124. Próximo: mesma estrutura de tamanhos com três ligações na componente maior; em particular, decidir a geometria saturada quando existem oito ligações e só sete cores.

## generate.py

```
"""All labelled placements up to exchanging indistinguishable singleton leaves."""
import csv
from itertools import combinations, product
from pathlib import Path

catalog = Path(__file__).resolve().parents[1] / '103/forests.tsv'
for edges, embedding, _ in list(csv.reader(catalog.open(), delimiter='\t'))[1:]:
    core = [tuple(map(int, e.split('>'))) for e in edges.split()]
    if not embedding.strip() or len(core) != 5:
        continue
    for targets in combinations(range(7), 2):
        rest = sorted(set(range(7)) - set(targets))
        for parents in product((7, 8), repeat=2):
            arcs = core + [(7, 8)] + list(zip(parents, targets)) + list(zip(range(9, 14), rest))
            if len({x for x, y in arcs}) != 11:
                continue
            reached = {0}
            for _ in range(14):
                for x, y in arcs:
                    if x in reached or y in reached:
                        reached.update((x, y))
            if len(reached) == 14:
                print(' '.join(str(14*x+y) for x, y in arcs))

```

## Sumner24125.lean

```
import Lean
namespace Sumner24125

theorem pairReserve (bad : Fin 7 → Nat)
    (budget : bad 0 + bad 1 + bad 2 + bad 3 + bad 4 + bad 5 + bad 6 ≤ 50) :
    ∃ i, 12 ≤ 19 - bad i := by
  apply Classical.byContradiction
  intro no
  have bound (i : Fin 7) : 8 ≤ bad i := by
    have h : ¬ 12 ≤ 19 - bad i := fun h => no ⟨i,h⟩
    omega
  have := bound 0
  have := bound 1
  have := bound 2
  have := bound 3
  have := bound 4
  have := bound 5
  have := bound 6
  omega

theorem afterTwo (c used : Nat) (hc : 7 ≤ c) (hu : used ≤ 2) : 5 ≤ c-used := by omega

theorem grow (k : Nat) (positive : 0 < k) :
    4+3 = 7 ∧ 3+(2*k-1) = 2+2*k := by omega

#print axioms pairReserve
#print axioms afterTwo
#print axioms grow
end Sumner24125

```
