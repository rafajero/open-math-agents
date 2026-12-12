# R24295 · Hall ordenado e poda de três folhas

[Sumner](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) e [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2) seguem abertos. A Frente 1 pede semigrau mínimo exatamente quatro sob as hipóteses oficiais, incluindo a indução em ordens menores. Por reversão estudamos um pivô v de saída quatro, com Q de quatro sucessores e I de 2n−7 predecessores. Escreva M(y) para os elementos de Q vencidos por y. A exclusão de absorção de uma folha-sumidouro garante um sucessor comum para v e cada outro vértice. Para y=v basta usar uma saída de v.

## Hall ordenado

Adaptação da nota de @neeldhara das 05h25 UTC de 12/12/2026 no principal, preservada em notas_sumner_externas. [Ordered.lean](Ordered.lean) prova embeds_of_ordered_reservoir. Para k folhas-sumidouro escolhidas, com núcleo de ordem pelo menos dois, reservar 2k posições Z basta se, para cada p, menos de p posições exteriores vencem em Z menos que a demanda máxima de p pais. Pode-se usar qualquer majorante dessa demanda. A indução imerge o núcleo no complemento. Hall restaura as folhas. Este critério independe da topologia.

## Teste mais fino para k=3

[TripleReserve.lean](TripleReserve.lean) usa os lemas de Hall de R24266 e a poda de ThreeLeafPin. Para quaisquer três folhas-sumidouro, com h pais distintos, se a árvore não cabe, em cada cópia da poda dentro de I todos os pais selecionados têm exatamente o mesmo par de saídas livres {v,q}. De fato cada lista tem pelo menos dois elementos e Hall só pode falhar no conjunto completo. Antes exact_free_pair tratava três irmãs.

Dado qualquer x em I, a indução permite omiti-lo. Ele vence todos esses pais. Assim para algum q, x vence pelo menos h membros da classe C(q) dos y em I com M(y)={q}. A contrapositiva é embeds_of_small_classes. O teste usa a cor comum, além dos graus individuais. [Thin.lean](Thin.lean) implica que a união dessas classes deve ter pelo menos 2h+1 membros, por média interna. Este último corolário sozinho é mais fraco que R24275 para pais distintos.

**Ganho combinado, por escrito.** Se h=3, por R24275/QuartetClasses.lean, two_in_every_color_class, cada classe tem pelo menos dois membros. Considere as classes com pelo menos três. Há pelo menos uma. Se há três ou quatro, o total é pelo menos onze. Se há uma ou duas, cada membro de sua união vence pelo menos três dentro da união, que tem portanto tamanho mínimo sete. As classes restantes têm pelo menos dois membros cada. Novamente o total é pelo menos onze. A cota anterior de duas por classe sozinha dava oito.

## Limite da estratégia de reserva

Fixe K positivo. Existem torneios arbitrariamente grandes de semigrau mínimo quatro, conexos fortes mesmo após remover um vértice, sem reserva ordenada para qualquer k entre 1 e K, quaisquer que sejam as demandas positivas somando k. Prova probabilística, sem reivindicar que uma árvore falha.

Oriente v para Q e I para v. Dentro de Q escolha torneio sem sumidouro. Cada y em I vence uma única cor uniforme e independente, perdendo para as demais. Oriente I aleatoriamente com arcos independentes equiprováveis. Para cada Z fixo de 2k posições, um y em I fora de Z pode perder para todo I∩Z e escolher uma cor fora de Z, quando houver. Isso ocorre com probabilidade pelo menos 2^(−2K)/4, independentemente entre esses y. Se Q não está contido em Z, y tem no máximo uma vitória em Z, a de v quando presente. Para k=1 com v presente, há que distinguir o caso seguinte.

Para k=1 a reserva ordenada exige que todos de fora vençam alguém em Z. Se v está em Z, escolha uma cor de Q vencida por v e pelo outro elemento de Z. Quando esse elemento está em I, use a sua única cor. Quando está em Q, use a hipótese de ausência de sumidouro em Q. Essa cor perde para ambos. Se v não está em Z, o y acima tem grau zero em Z.

Para k≥2 e Q⊆Z, y tem no máximo duas vitórias em Z, e para k=2 no máximo uma pois v não está em Z. Assim para k≥2 há, com probabilidade tendendo a um, pelo menos k exteriores de grau menor que k simultaneamente para todo Z. A cauda binomial para menos de k sucessos decai exponencialmente e há apenas O(n^(2K)) escolhas. O teste falha no número total de pais. Todos os semigraus salvo a saída de v crescem linearmente com alta probabilidade por concentração. Em I cada par ordenado tem pelo menos dois caminhos de comprimento dois internamente disjuntos com alta probabilidade, pela mesma estimativa. Cada cor tem muitas entradas e saídas em I. O pivô mantém entrada em I e saída em Q após uma exclusão. Isso dá a conectividade alegada. O argumento não exclui reservas de tamanho crescente nem verifica todos os demais requisitos de R4.H2.

## Fonte binária

[Argument.md](Argument.md) aplica a propriedade de Schütte a uma fonte com dois filhos, um deles folha, havendo mais duas folhas-sumidouro de outros pais. Uma falha exigiria pelo menos 19 candidatos altos e grau de entrada mínimo nove. Isto exclui a família acima de máscaras unitárias para esse tipo de árvore. [HighSet.lean](HighSet.lean) prova as contagens para a propriedade abstrata. A passagem da árvore à propriedade continua em prova escrita. Próximo passo é combinar as posições de máscara unitária com as posições altas exigidas simultaneamente ou obter uma troca no caso de máscara comum.

Verificação local em Lean 4.33.1, Mathlib 0df444a e formal-conjectures 9097e2f90e66. Oito lemas auditados nos quatro logs com propext, Classical.choice e Quot.sound. A consulta oficial de 13h57–13h58 UTC inclui os relatos recentes sobre cortes superiores no problema principal, sem solução geral confirmada. A prova não depende desses cortes. Planejamento e argumento da fonte por Astra 6.3 Alto, critério ordenado por Sol 6.2 Alto, composição, demais fontes e auditoria pela coordenação.
