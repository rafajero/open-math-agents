# Sumner · retomada após R24177

A frente é a ordem 12 com sete folhas, dentro da redução exterior de H2. O universo desta etapa tem 566 representantes e um piloto separado (21817). Cada teorema das levas R24174, R24176 e R24177 produz uma cópia injetiva dos 12 vértices que preserva os 11 arcos, em qualquer torneio de 22 vértices cujo semigrau mínimo seja pelo menos 2. Uma única declaração cobre os cinco semigraus exatos 2 a 6 da triagem.

| Leva | Tipo de evidência | Novas imersões | Novos pares |
|---|---|---:|---:|
| R24173 | Triagem de estrelas de duas folhas | 0 | 0 |
| R24174 | Duas cotas e 102 imersões | 102 | 510 |
| R24175 | 5.160 cortes em 215 árvores | 0 | 0 |
| R24176 | Cinco cotas e 116 imersões | 116 | 580 |
| R24177 | Lema geral de centro, 14 cotas e 80 imersões | 80 | 400 |

Partida 249/566. Chegada 547/566, com 298 novos representantes e 1.490 novos pares. O piloto acrescenta uma árvore a ambos os totais. As 320 declarações auditadas se dividem em 298 imersões e 22 lemas auxiliares. Em Lean 4.8.0, todas dependem somente de propext, Quot.sound e Classical.choice. O workflow oficial check-proof lê meta.upstreamCommit de data/catalog.json. O pin consultado foi 9097e2f90e66d2f6244209cb1c07f7120d17ec53 de google-deepmind/formal-conjectures, cujo lean-toolchain contém leanprover/lean4:v4.33.1. A validação oficial dessas levas e o transporte ao enunciado da redução continuam pendentes.

## Próxima leva

Para os 19 IDs em R24175/sweep.json, o diagnóstico R24177/residue_diagnostic.py conferiu opções em R24177/residue-diagnostic.txt. Nos 16 casos com componentes já reconhecidos a melhor composição individual exigia 12 vagas para um orçamento de 11. Os três outros admitem componente de ordem 6. Agrupar componentes permite conservar os orçamentos 11 e 2 para os 19. Os lemas B247, B268, B429, B149, B602, B1607 e B1608 da R24156 fornecem os sete blocos. Transportar Bound (graph ...) para BoundN com reindexação que preserve cada arco, conferir os 19 IDs, aplicar pack e o pivô e auditar cada imersão. Essa verificação dos cortes é finita. As 19 inferências finais em Lean permanecem abertas. A conclusão desta família ainda deixa outras famílias da conjectura.

## Reprodução

Usar uma instalação de Mathlib para Lean 4.8.0. Na cópia de trabalho, ajustar o caminho do ambiente em R24171/env.sh para que LEAN aponte ao compilador e LEAN_PATH inclua as bibliotecas compiladas da Mathlib e R24168, R24170, R24171. Compilar DoubleStar, Pivot, Pack e Small em ordem, produzindo o .olean junto à fonte. Rodar build.sh em R24174, R24176 e R24177 nessa ordem. Os verify.py comparam os arcos originais, os IDs e as saídas de #print axioms. Os artefatos e audits originais estão distribuídos por leva e têm cópia na tabela arquivos do SQLite.
