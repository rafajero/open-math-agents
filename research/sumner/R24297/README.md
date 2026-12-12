# Sumner R24297 · Dois ramos de sentidos opostos

O [principal](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) e [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2) permanecem abertos na consulta das 14h59 UTC de 12/12/2026. Estes são critérios suficientes auxiliares para a Frente 1. Os demais ramos e folhas podem ter qualquer orientação.

## Centro sem folha própria

[TwoSides.lean](TwoSides.lean), two_sides. Tome n ≥ 5, a indução de Sumner nas ordens menores, uma árvore orientada de ordem n, um torneio de ordem 2n−2 com um vértice de saída ≤ 4. Em x → r → z, considere os ramos de x e z após remover r, de ordens a e b. Escolha uma folha-sumidouro no primeiro, uma diferente de z no segundo e uma terceira fora dos dois. Basta

    max(1,2a−4) + max(1,2b−4) ≤ n.

Não se exige folha própria em r. [OppositeDual.lean](OppositeDual.lean) inverte simultaneamente todas as setas, com folhas-fonte e grau de entrada ≤ 4.

[Opposite.lean](Opposite.lean) contém o argumento para partes da floresta podada. Se a imersão falhasse, a poda tripla de R24295 deixaria somente um par de posições disponíveis para os pais escolhidos. As outras n−1 posições livres vencem todos esses pais. Particione-as em quem vence a imagem de r e quem perde para ela. O primeiro conjunto serve para mover o ramo que entra, o segundo para o que sai. Se ambos fossem insuficientes, a soma seria no máximo n−2. A indução imerge a parte escolhida, descontada a folha retirada. O novo pai vence sua imagem antiga e a usa como folha. As outras duas folhas ficam com o par reservado. A prova também vale para partes com mais de uma aresta de fronteira, conforme as hipóteses do lema.

## Duas entradas

[Classify.lean](Classify.lean). Sem sumidouro interno, qualquer ramo que entra em r e não contém folha-sumidouro é uma arborescência dirigida a r. De fato há tantas saídas no ramo quanto vértices, contando a única aresta externa. Cada vértice tem pelo menos uma saída e portanto exatamente uma. Se duas entradas contêm cada uma um vértice com duas saídas e r tem uma folha-sumidouro, segue a imersão para n ≥ 7 com as mesmas hipóteses de indução e torneio. Um sumidouro interno já permite aplicar R24220, dispensando sua exclusão no teorema de imersão.

## Limite verificado

[check.py](check.py) testa duas árvores de 37 vértices. Há três braços de quatro arestas a partir de r, dois de entrada e um de saída, com oito folhas por ponta. No caso misto uma das 24 folhas é fonte. Em cada árvore os 289 subconjuntos conexos de quatro vértices falham no teste do coração oficial. Fora do coração cada componente teria de ter entrada unitária em todos os seus vértices ou saída unitária em todos eles, contando os graus na árvore toda. As demais condições numéricas sobre a árvore são satisfeitas. Nenhum merge_cut se aplica e ambos os cortes candidatos de two_sides custam 40 > 37. Não há teste de hospedeiro ou alegação de não imersão. Outros critérios podem resolver esses exemplos.

## Reprodução

Lean 4.33.1, Mathlib do ambiente R24296. Reutilizar os módulos de R24295 e R24296. Compilar Opposite, TwoSides e OppositeDual nessa ordem. Classify depende de Merge. Logs com oito declarações auditadas, apenas propext, Classical.choice e Quot.sound. As extensões de Argument.md são provas escritas separadas.
