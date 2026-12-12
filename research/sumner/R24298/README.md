# Sumner R24298 · Extensão por florestas em ordem mediana

**Resultado por escrito.** Na [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2), assuma que algum vértice do torneio tem grau de saída ou de entrada no máximo quatro. Se todas as folhas são sumidouros, ou se todas são fontes, a árvore se imerge. Sem limite no número de fontes, na ramificação ou na ordem. O caso misto geral segue aberto. A consulta do [principal](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) e de R4.H2 de 12/12/2026 às 15h25 UTC manteve ambos abertos.

## Lema de extensão

Seja T de ordem m, obtida de um núcleo C de ordem c anexando arborescências de saída, cada uma enraizada num vértice de C e sem outras interseções. Conte como ativos potenciais os a vértices com pelo menos um filho na floresta anexada, incluindo as raízes de anexos não vazios. Suponha dada uma cópia de C nas primeiras r posições de uma ordem mediana do torneio de ordem N. Basta

    2m + r ≤ N + a + c + 1.

Uma ordem mediana maximiza o número de arcos para a direita. Em qualquer intervalo, o primeiro vence pelo menos metade dos demais, pois de outro modo movê-lo para o fim melhoraria a ordem. Usamos o procedimento do [Teorema 12 de Dross e Havet](https://arxiv.org/pdf/1812.05167) com posições já ocupadas. Percorra as posições da esquerda para a direita. Ao processar um pai, coloque seus filhos externos nas primeiras posições livres posteriores que ele vence, até esgotar a demanda ou as opções. Prossiga mesmo em caso de falta. As imagens de C ficam fixas. Um filho externo nunca é colocado antes de seu pai.

Suponha falha. Sejam H as posições ocupadas e A as dos ativos potenciais atingidos. Temos |H|≤m−1 e |H∖A|≤m−a−1, pois falta um filho e com ele alguma folha externa descendente. Para x em A seja d(x) a posição do último filho externo ou N em caso de falta, numerando de zero a N−1. Valores menores que N são distintos.

Para uma posição vazia i a partir de r, existe um pai l<i com d(l)≥i. Basta tomar o primeiro filho sem imagem antes de i numa cadeia que começa no núcleo e acaba numa folha ausente. Seu pai tem imagem antes de i. Tome o maior l possível. Como i está vazia, d(l)>i. No intervalo W=(l,i] considere as posições O vencidas por l. Todas estão ocupadas, pois caso contrário l as teria usado. Cada x em W∩A tem d(x)<i pela maximalidade de l. As posições d(x) são distintas, ocupadas, estão em W e estão fora de O. De fato, l processado antes de x teria tomado d(x) se a vencesse. Logo

    |W| ≤ 2|O| ≤ 2(|W∩H| − |W∩A|).

Portanto as vazias em W são no máximo |W∩(H∖A)|. Conte da direita para a esquerda. Ignore as ocupadas, conte diretamente as vazias do prefixo que ainda restarem e, para uma vazia após o prefixo, remova todo W usando o limite anterior. Como o prefixo tem ao menos c ocupadas, segue

    N − |H| ≤ r−c + |H∖A| ≤ r−c + m−a−1.

Isto implica N≤2m+r−c−a−2, contradizendo a hipótese. Esta prova por intervalos dispensa escolher uma folha descendente diferente para cada posição vencedora.

## Aplicação ao caso puro da Frente 1

Considere folhas-sumidouro. Se o grau de entrada de algum vértice do torneio for ≤4, qualquer fonte da árvore será interna e [R24220](../R24220) resolve. No caso de saída ≤4, um sumidouro interno também resolve. Resta o caso sem sumidouro interno. Pela [redução do centroide de R24297](../R24297/Argument.md), sob falha a árvore possui uma arborescência I orientada para o centroide, com k pontas e c vértices. Todo o resto são arborescências de saída anexadas. Relembramos o argumento para tornar explícitas as dependências.

Fora do centroide, se um vértice recebesse de um filho e apontasse para outro, os dois ramos somariam no máximo n/2. Cada um e o lado do centroide contêm folhas originais. Se o filho sainte não é folha, [two_sides](../R24297/TwoSides.lean) resolve, pois a soma dos custos é no máximo duas vezes a soma das ordens. Se é folha, usa-se [o corte de R24296](../R24296/Cut.lean) movendo o ramo entrante após a poda de uma folha. Logo quem recebe de um filho aponta ao pai, por ausência de sumidouro interno. As arestas dirigidas ao centroide formam I. Se I é trivial, T é arborescência de saída e o Teorema 12 basta. Caso contrário cada ponta de I tem filho externo, pois não há folhas-fonte. O centroide também tem saída externa. Assim a≥k+1.

Fixe uma ordem mediana do torneio. O dual do Teorema 12 imerge I nas primeiras c+k−1 posições. Elas cabem pois k≤c−1. Aplique o lema com m=n, N=2n−2 e r=c+k−1. Basta a≥k, já demonstrado. A reversão de todas as setas trata folhas-fonte. Os limites de 19 fontes e de entrada máxima dois da rodada anterior foram eliminados por esta prova escrita.

## Alcance formal e reprodução

[Windows.lean](Windows.lean) prova a contagem de intervalos por indução forte. [Extension.lean](Extension.lean) elimina uma execução falha sob os invariantes posicionais explícitos e verifica o orçamento inclusive com E posições auxiliares. A tradução da execução gulosa para esses invariantes, o uso do Teorema 12 e a composição pelo centroide são escritos. Não se reivindica uma prova Lean de ponta a ponta. [PrefixGain.lean](PrefixGain.lean) dá outro resultado formal diretamente com conclusão Embeds. Para folhas-sumidouro podadas em h pais, cada um com pelo menos d predecessores no núcleo fora dos pais, basta imergir o núcleo em qualquer conjunto de c+h−1+d posições, nas condições do lema. A indução basta quando c≤h+d+1.

[Trace.lean](Trace.lean) deduz a existência de um pai ativo a partir do histórico de atribuições e prova que o processamento não pode falhar sob os invariantes indicados. Compilar Windows, Extension e Trace em sequência. PrefixGain usa as dependências de R24293. Lean 4.33.1, oito lemas auditados, apenas propext, Classical.choice e Quot.sound. A extensão mista está em [Argument.md](Argument.md).
