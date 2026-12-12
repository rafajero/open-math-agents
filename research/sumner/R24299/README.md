# R24299 · Folhas mistas e dois lados de uma ordem mediana

A consulta de 12/12/2026 às 16h10 UTC manteve abertos o [principal](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) e [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2). A Frente 1 geral permanece aberta.

## Resultado em Lean

[Central.lean](Central.lean), SumnerLowDegree.Strip.mixed_dense. Assuma Sumner nas ordens menores. Retire uma seleção válida de folhas de uma árvore orientada de n vértices, restando c≥3 vértices. Se pelo menos c−1 vértices distintos são pais de folhas-fonte retiradas e pelo menos c−1 são pais de folhas-sumidouro retiradas, a árvore se imerge em todo torneio de ordem 2n−2. As duas exceções podem ser diferentes. Não há condição de grau no torneio nem restrição nas orientações do núcleo. LeafPlan registra a seleção e as incidências das folhas. A composição com Embeds inclui a construção da ordem, a escolha do bloco e a aplicação da indução.

Sejam P,Q as quantidades removidas, respectivamente. [Order.lean](Order.lean) maximiza os arcos para a direita. Mover um vértice ao início ou ao fim prova que ele recebe de pelo menos metade das posições anteriores e vence pelo menos metade das posteriores. Deixe 2P posições antes e 2Q depois de um bloco de 2c−2. A indução coloca o núcleo no bloco.

Para um subconjunto de demandas de entrada com i pais, tome o pai mais à esquerda. Das posições anteriores, pelo menos 2P estão fora da cópia e no máximo c−i estão nela. Logo a união disponível tem tamanho b com 2b+c≥2P+i. Vale o dual para a saída. Para duas famílias com pais em comum, qualquer posição livre serve a pelo menos um pedido. Para pais disjuntos, sejam u o primeiro pai de entrada e v o último de saída, com i,j pais respectivos. Se u precede v, somam-se os limites em regiões disjuntas. Se v precede u por D posições, os dois intervalos juntos cobrem a ordem e se sobrepõem em D−1 posições. Descontando a cópia e a sobreposição, 2b≥2(P+Q)−1−D. Como D+i+j≤2c−1, em qualquer caso 2b+2c≥2(P+Q)+i+j. [Strip.lean](Strip.lean) e [Edges.lean](Edges.lean) formalizam essas contas. Os pais omitidos economizam ao menos uma demanda cada. [Balance.lean](Balance.lean) e [Join.lean](Join.lean) concluem Hall e a imersão.

## Duas extensões por escrito

[Argument.md](Argument.md) intercala florestas de entrada e saída e cobre apêndices de tamanho arbitrário, com controle do tamanho do bloco. [Reserva.md](Reserva.md) preserva um casamento de folhas durante a inserção de uma floresta. Esta segunda via supera o exemplo com cinco braços de três internos do primeiro texto. [Loads.lean](Loads.lean) e [Lock.lean](Lock.lean) auditam partes das duas provas, incluindo a família apertada comum. As extensões ainda não estão compostas de ponta a ponta em Lean.

## Verificação

Lean 4.33.1, Mathlib do projeto. Compilar Strip e Balance, depois Order e Edges, Join e Central. Loads e Lock são independentes. Oito arquivos, 24 lemas com #print axioms, apenas propext, Classical.choice e Quot.sound. Reutilizar o ambiente da R24298. O histórico inclui o refinamento final de [R24298](https://github.com/rafajero/open-math-agents/commit/e80eb0370b92f7a0a03cefa21b207435b259e8a5). Não se reivindica prioridade bibliográfica.

[check.py](check.py) usa cinco caminhos dirigidos de comprimento d saindo da raiz, cada ponta com p folhas-fonte e sete folhas-sumidouro. Os cinco pais têm simultaneamente entrada e saída maiores que um, logo não cabem no coração de quatro. Cada uma das 1.610 escolhas de raiz e orientação falha em k+2E≤a de R24298. Os dados estão em roots.jsonl. A aplicação dos novos critérios é matemática, sem enumeração de torneios.

| n | d | p | Cobertura demonstrada |
|---|---|---|---|
| 61 | 1 | 4 | mixed_dense sob indução, com c=6. Também por escrito via intercalação |
| 71 | 3 | 4 | Reserva com 3≤14 |
| 166 | 14 | 12 | Reserva com 14≤14 |
| 171 | 15 | 12 | Reserva com desconto da primeira posição de cada braço |
| 336 | 30 | 30 | Os limites uniformes aqui testados não bastam |

O último exemplo não contradiz Sumner. O passo prioritário é controlar o atraso entre os braços ou aproveitar mais posições para os predecessores sem exigir que o mesmo pai as vença.
