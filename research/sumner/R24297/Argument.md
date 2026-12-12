# R24297 · Forma residual no centroide

**Prova informal auxiliar para a Frente 1.** Conservamos a indução de R4.H2, n≥10, o torneio de ordem 2n−2 e um pivô com grau de saída no máximo quatro. Os resultados valem com todas as orientações invertidas para o pivô de entrada pequena. As reduções estruturais abaixo complementam os cortes em Lean. Não demonstram R4.H2.

## Dois cortes em sentidos opostos

Escolha r com dois ramos distintos A→r→B de ordens a,b. Exija uma folha-sumidouro em cada ramo e uma terceira fora de ambos. A de B deve ser distinta do vizinho imediato de r. As outras folhas podem ter quaisquer orientações. Basta

    max(1,2a−4) + max(1,2b−4) ≤ n.

Na poda tripla das três folhas, uma falha dá a reserva de n−1 posições de [R24296](../R24296/Argument.md), todas vencendo os pais selecionados. Particione a reserva entre entradas e saídas da imagem de r. Se ambos os lados ficassem aquém dos respectivos custos da fórmula, somariam no máximo n−2. Portanto algum deles acomoda por indução o seu ramo podado. Preserve a cópia externa e use a antiga imagem do pai interno para a folha desse ramo. As outras duas usam o par reservado. O centro r não precisa ter folha. Ver [Opposite.lean](Opposite.lean) e [TwoSides.lean](TwoSides.lean).

Com sinais mistos, cada ramo A→r sem folha-sumidouro é uma arborescência de entrada para o vizinho de r, após excluir os sumidouros internos por R24220. Com efeito, cada vértice do ramo tem saída e há exatamente |A| arcos com origem no ramo, incluindo a ligação. Esta é a razão de tratar separadamente as entradas sem folha-sumidouro.

## Todas as folhas são sumidouros

Suponha falha. Não há sumidouro interno por R24220. Enraíze a árvore subjacente num centroide o, isto é, cada ramo em o tem no máximo n/2 vértices. Existe tal vértice avançando sempre para o lado de peso superior a n/2 até não haver mais avanço.

Em todo vértice r diferente de o os arcos aos filhos têm um só sentido. De fato, se houver um filho entrante e outro sainte, os respectivos ramos A,B somam no máximo n/2. Cada lado de uma aresta contém folha original, inclusive o lado em direção a o. Se o filho sainte não for folha, o critério acima se aplica. Se for folha, selecione-a junto de uma folha de A e uma do lado em direção a o. A folha do filho marca o próprio r. Mova A sem uma folha pelo corte simples de [R24296](../R24296/Cut.lean), pois 2(|A|−1)+2≤n.

Por isso, quando r≠o recebe de um filho, tem de apontar ao seu pai na árvore enraizada. Caso contrário seria sumidouro interno. Seguindo até o, os arcos para a raiz formam uma única arborescência de entrada I incluindo o. Se não houver tais arcos, a árvore toda é uma arborescência de saída e a exclusão do coração de quatro a elimina. Os arcos restantes formam arborescências de saída presas unicamente em o e nas pontas de I. Cada ponta tem ao menos um filho fora de I, pois seria folha-fonte se não tivesse. Também o tem ao menos um filho fora de I pela ausência de sumidouro interno. As fontes de T são exatamente as pontas de I, logo são pelo menos duas pela exclusão do coração de quatro.

Além disso, o não pode ter folha própria. Se a tivesse, um ramo entrante em o poderia ser movido pelo corte simples. De fato, fora desse ramo há outra folha além da própria, pois os demais ramos têm ao todo pelo menos n/2−1 vértices e cada um contém uma folha.

## Cota para a parte central

Sejam k o número de pontas de I, s o número de internos de T fora de I, e P um caminho de uma ponta até o. Escreva j para o número de vértices de entrada pelo menos dois em P, contando o se aplicável, e d para o número de arestas em P. A imersão segue se

    k ≤ s + 2j + d + 1.

Escolha como raiz a ponta inicial de P. Use o [critério escrito da R24289](../R24289/Directed.md), baseado no [Teorema 12 e na construção do Lema 15 de Dross e Havet](https://arxiv.org/pdf/1812.05167). O número a de vértices com algum filho ao qual enviam arco é pelo menos k+1+s+(d−1). Contamos as k pontas, o centroide, os s internos externos e também todos os d−1 vértices estritamente internos de P, que agora apontam ao próximo filho. Os quatro grupos são disjuntos. A soma dos excessos de entrada em I é k−1. Na nova raiz, a soma dos excessos de filhos entrantes, D₀−b, cai exatamente em j, pois cada ramificação do caminho perde um filho entrante. Assim a≥2(D₀−b)+1 sob a condição anunciada.

## Até dois vértices internos externos

O caso s=0 foi excluído pela saída de o sem folha própria. Apague todas as folhas e chame de C o núcleo de ordem c. Se s=1 ou 2, siga de o um caminho dirigido de comprimento máximo no núcleo até p. Seu comprimento é pelo menos um. Resta no máximo um vértice q do núcleo fora de I e desse caminho. Há pelo menos k+1 pais de folhas em T, pois cada ponta e o têm uma parte de saída própria e cada uma contém pelo menos um pai, em conjuntos disjuntos.

Inverta os arcos de C e enraíze em p. Sem q temos uma arborescência de saída com k folhas. Se q existir, na orientação original ele é filho de t nesse núcleo. Na orientação invertida q aponta para t. O vértice t não é p pela maximalidade do caminho. Seja f o pai de t na arborescência sem q. Substitua q→t por f→q. A arborescência obtida tem k+1 folhas. Pelo algoritmo do Teorema 12, as posições dos dois filhos t,q de f podem ser atribuídas na ordem desejada depois de reservadas, antes de processar os filhos. Dê a q a posição que vence a outra no torneio invertido. Isto restaura q→t. Esse é o caso de uma única aresta contrária na construção do Lema 15. Logo bastam c+k posições em ambos os casos. Voltando à orientação original, o [prefixo de R24293](../R24293/README.md) tem tamanho c+h−1≥c+k para h pais, e repõe todas as folhas por Hall.

## Consequência e lacuna

Com entrada máxima dois, escolha P que maximiza j. Então k≤2ʲ, por indução no número de bifurcações por caminho, e d≥j. Para s≥3 basta k≤3j+4. Para j≤4 temos 2ʲ≤3j+4 e para j≥5 temos 3j+4≥19. Portanto até 19 fontes a conclusão segue sem limite de ordem. Esta extensão é uma prova escrita separada dos lemas Lean. Não se afirma que 19 seja ótimo.

No caso puro, resta considerar s≥3 e k≥s+2j+d+2 para todo P. Para entrada máxima dois isso requer ao menos 20 fontes. No caso misto, um ramo entrante composto só por fontes nas pontas permite liberar imagens reimergindo esse ramo na reserva, se o centro estiver marcado e o tamanho couber. Isso não basta para recompor uma folha faltante, pois nenhuma das imagens liberadas é necessariamente vencida por um pai selecionado. A alternativa prioritária é adaptar o argumento de prefixo a vários vértices externos fora do caminho, controlando o custo das ramificações.
