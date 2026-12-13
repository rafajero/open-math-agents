# Sumner R24316 · Dois ramos desiguais e a faixa de R24315

12/12/2026 · Resultado parcial na indução de [R4](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2).

## Enunciado formalizado

Seja D uma árvore orientada de ordem n e seja G qualquer torneio de ordem 2n−2. Assuma Sumner nas ordens menores que n. Um vértice o recebe de um ramo A de ordem a e envia para dois ramos B,C de ordens b,c. As orientações internas são livres. A partição com as três arestas de ligação é a hipótese explícita [Mixed.Layout](../R24312/Parts.lean). Se

**2 ≤ a ≤ b+c e 1 ≤ c ≤ b ≤ 2c+5,**

então D se imerge em G. Vale também para o dual, invertendo simultaneamente todos os arcos. Não há hipótese de semigrau. Em particular, um contraexemplo de ordem mínima global não admite tal configuração.

Em [Universal.lean](Universal.lean), SumnerLowDegree.Sequence.universal e universalDual concluem Embeds D G. O corolário equal cobre todo s≥1 quando b=c=s. A hipótese de indução permanece explícita. O caso geral da conjectura continua aberto nesta abordagem.

## Prova anterior, com os parâmetros originais

[Original.lean](Original.lean), bandOriginal, preenche a hipótese local de [Pivot.finish](../R24315/Finish.lean) para os 33 tamanhos s=6,…,38. Conserva as seis escolhas, m=4s−2 de 6 a 11 e m=4s−4 de 12 a 38. Usa [Pivot.star](../R24315/Star.lean) com quatro candidatos e até seis pontos adicionais. Assim a [prova escrita](../R24315/README.md) foi verificada também com os parâmetros originais, independentemente da estimativa numérica alternativa abaixo.

## Parte estrutural comum

1. [Pruning](Pruning.lean) maximiza o tamanho de um conjunto E de até uma ou duas retiradas, fechado para predecessores em B∪C e sem as duas raízes de ligação. Se a meta é atingida, a floresta restante cabe por indução. Se não, todo vértice restante distinto de o recebe um arco da parte restante. [Sparse](Sparse.lean) conta arestas na floresta e prova a unicidade do predecessor. Resta uma arborescência de saída.
2. [Order](Order.lean) maximiza o número de arcos para a direita. Mover o primeiro ponto para o fim de um intervalo dá a propriedade de metade. [Pass](Pass.lean) escolhe o pai de menor posição entre os que ainda têm filhos pendentes e vencem a posição atual. [Complete](Complete.lean) constrói os dados exigidos por Trace de R24298 e prova outward. Uma arborescência de r vértices com j vértices que têm filhos cabe em N pontos se 2r≤N+j+1. Este lema independe da hipótese de indução.
3. [Arms](Arms.lean) conta os pais. Para dois braços restantes de pelo menos dois vértices há pelo menos três pais, contando o centro. Com três, ambos são estrelas. Com quatro, ao menos um é estrela. [StarCopy](StarCopy.lean) constrói a cópia da estrela por uma bijeção entre folhas e sucessores escolhidos.
4. [Pivot.lift](../R24315/Lift.lean) recoloca E nos pivôs antigos, evitando o centro efetivamente escolhido. Cada pivô antigo vence o conjunto de sucessores comuns. [Pivot.fixed](../R24315/Bridge.lean) trata a cópia inteira sem retiradas.

## Ajuste para tamanhos desiguais

Escreva d=b+c e t=max(2b−2,b+2c−2) quando c≥2, também t=12 em (7,1). Para d≤9, exceto (7,1), use [R24312](../R24312/Repair.lean). Para d≥84 use [R24314](../R24314/Flex.lean). Nos demais casos, as três primeiras escolhas usam 2d posições. [LocalFork](LocalFork.lean) fornece o passo tardio.

| Parâmetro | Posições m | Meta de retiradas | Caso em que a contagem de pais pode falhar |
|---|---:|---:|---|
| (7,1) | 15 | 1 | Nenhum. O centro e um pai no ramo maior bastam. |
| 10≤d≤22 | 2d−2 | 1 | Nenhum. Três pais bastam. |
| 23≤d≤50 | 2d−3 | 2 | Sem retiradas, três pais. Use a estrela maior. |
| 51≤d≤83 | 2d−4 | 2 | Sem retiradas, até quatro pais. Use qualquer braço que seja estrela. |

Em [Stars](Stars.lean), para uma estrela de ordem s e outro ramo de ordem z, escolha k candidatos de grau de saída pelo menos s−1. Para cada candidato marque os sucessores sem predecessor comum com ele entre os candidatos. A soma das marcas é no máximo m. Como m<ks, algum candidato tem no máximo s−1 marcas. Inclua essas marcas nas folhas. Reserve os predecessores desse candidato entre os candidatos e mais até sete pontos para dominar os demais predecessores. Sobram pelo menos 2z−2 lugares para o outro ramo. Nos dois últimos intervalos, k=4 e k=7 respectivamente.

[ChainWide](ChainWide.lean) e [Seven](Seven.lean) usam a mesma reserva de até d−2 pontos para qualquer centro permitido. Com i pivôs e L sucessores comuns, o próximo tamanho h satisfaz 2h+2≤L+m, usando m=2d nas três primeiras vezes. Sob falha, h+i+1>2d+2. Partindo de L≤4d vem uma contradição em até sete passos. Para i≤4 é possível usar 2t+2i≤3d+5 em lugar da condição uniforme 2t+4≤3d. Isso elimina a restrição intermediária b≤3c.

Em (7,1), i=3 e h=9, a estimativa direta perde uma posição. [Eight](Eight.lean) permite descartar um pivô. Caso cada descarte individual subisse h para pelo menos 16, os três conjuntos de novos sucessores seriam disjuntos, cada um de tamanho pelo menos sete. Só há 32−1−3−9=19 posições disponíveis. Com dois pivôs, qualquer h entre 9 e 15 satisfaz as duas contas.

## Reprodução

Lean 4.33.1, Mathlib v4.33.1, com os módulos anteriores no LEAN_PATH, em particular Bridge de R24315, Trace de R24298 e Repair de R24312. Executar `bash recheck.sh`. As [26 auditorias](axioms.txt) abrangem os 14 arquivos Lean, com propext, Classical.choice e Quot.sound como únicas dependências axiomáticas no conjunto.

`python3 check.py > tests.csv` reproduz 1.937 verificações aritméticas auxiliares. São 18 perfis pequenos, 729 cadeias, 1.103 orçamentos de estrelas, 33 cadeias originais e 54 orçamentos originais. A prova em Lean independe dessa bateria.

Consultados R4, R24298, R24312–15, Mathlib, quadros principal, R4.H2 e R4.H2.R2.H2 (30, 30 e 1 notas visíveis), Havet e Thomassé sobre ordens medianas e o resumo de [Ai e Lian](https://arxiv.org/abs/2608.11667). Cobertura parcial, sem reivindicação de prioridade. A construção da ordem e o uso da arborescência estão demonstrados localmente.

Próximo obstáculo para b>2c+5. No caso de grau de saída baixo, a conta para manter o ramo B e recolocar A exige t+b≤2d+3. Em b=2c+6 falta uma posição nessa conta. A falha dessa estimativa não implica falha da imersão.
