# R24298 · Ramos de entrada no caso misto

**Prova informal auxiliar.** A primeira parte vale para qualquer árvore orientada. A segunda usa o contexto indutivo de R4.H2 com n≥10 e um pivô de saída no máximo quatro. A inversão simultânea dá a versão para pivô de entrada pequena. Os resultados não fecham R4.H2 geral.

## Teste em qualquer raiz

Fixe uma raiz r da árvore T de ordem n≥2. Use pai e filho segundo a distância a r, independentemente do sentido dos arcos. Um filho é entrante se aponta para o pai, sainte se recebe o arco. Escreva

* I para a arborescência formada pelos vértices que alcançam r por caminho dirigido, incluindo r,
* c para sua ordem e k para o número de vértices de I sem filhos entrantes, com k=1 se I for trivial,
* a para o número de vértices de T com pelo menos um filho sainte,
* E para a soma, fora de I, de max(0, número de filhos entrantes menos um).

Então T se imerge em qualquer torneio de ordem 2n−2 se

    k + 2E ≤ a.

O teste de [R24289](../R24289/Directed.md) na mesma raiz pedia 2k−1+2E≤a. A diferença é que aqui I entra primeiro. Pode-se testar todas as raízes e também a árvore inversa.

**Construção.** Tome a floresta de arcos de filhos entrantes. Uma componente é I. Cada outra componente C, incluindo as unitárias, tem um único vértice x mais próximo de r. O pai f de x está fora de C e o arco é f→x. Sejam t a ordem de C e l o número de vértices sem filhos entrantes em C. A contribuição de C para E é l−1 pela soma dos graus de entrada em C.

Mantenha I intacta. Para cada C substitua os arcos internos por arcos de f para todos os vértices de C distintos de x, conservando f→x. Acrescente l−1 filhos fictícios a f. A árvore ampliada tem ordem n+E, com arborescências de saída presas a I. Os pais destas saídas, incluindo as dos vértices fora de I, são exatamente os a originais. De fato, todo f que ganhou filhos já tinha x como filho sainte.

Fixe uma ordem mediana do torneio. No prefixo de c+k−1 posições, imerja I pelo dual do Teorema 12 de [Dross e Havet](https://arxiv.org/pdf/1812.05167#page=5). Se c=1 use a primeira posição. A condição garante que o prefixo cabe, pois c≤n, k≤a e a≤n−1. Prossiga na ordem toda pelo guloso de saída da rodada. A desigualdade de capacidade de [Extension.lean](Extension.lean) é exatamente

    2(n+E) + (c+k−1) ≤ (2n−2) + a + c + 1.

Ao processar cada f, distribua suas posições livres posteriores vencidas, em ordem, pelos blocos de filhos. Cada bloco C recebe t+l−1 posições. Ali o dual do Teorema 12 fornece uma cópia de C, e os fictícios recebem a sobra. Todas as posições reservadas precedem o processamento desses filhos. Nenhuma escolha posterior interfere com os blocos já fixados. A construção é a do Lema 15 do mesmo artigo, aplicada apenas fora de I. Se faltassem lugares no processamento de algum f, uma atribuição arbitrária das posições parciais aos filhos restantes, seguida pelo guloso até o fim, já constituiria uma falha da árvore ampliada, proibida pela conta das janelas. Descartar os fictícios e restaurar os arcos de cada C recupera T.

Pode-se diminuir E se houver limites melhores que t+l−1 para as componentes, inclusive por partilha entre irmãs como em [R24290](../R24290). Basta reservar em cada f posições para uma cópia simultânea das suas componentes e contar em E a soma das sobras.

## Estrutura sob o pivô

Suponha falha de imersão nas hipóteses da frente. Por [R24220](../R24220) não há sumidouro interno. Assim todos os sumidouros são folhas. Se houver só um, a árvore inteira é uma arborescência de entrada, e o Teorema 12 dual basta. Suponha pelo menos dois.

Seja J a subárvore mínima contendo todas as folhas-sumidouro. As pontas de J são precisamente essas folhas. Toda componente fora de J é orientada para o ponto de ligação em J. De fato, seguir saídas a partir de qualquer vértice externo precisa levar a J, pois toda trajetória maximal termina num sumidouro. O caminho até J é único. Dê a cada vértice de J peso um mais o tamanho total das componentes ali ligadas e escolha um centroide ponderado o em J. Cada ramo de J em o tem peso no máximo n/2. O centroide não é ponta, pois as pontas têm peso um.

Em r≠o de J os filhos em J têm um só sentido. Se houvesse um filho entrante e um sainte, cada um dos dois ramos teria uma folha-sumidouro, e o lado de o também. Os tamanhos completos dos dois ramos somam no máximo n/2. Quando o filho sainte não é folha, o corte de [R24297](../R24297/TwoSides.lean) basta, pois cada custo é no máximo o dobro do tamanho respectivo. Quando é folha, esta marca r e vale o corte simples de [R24296](../R24296/Cut.lean). Esse raciocínio usa o peso integral dos ramos, inclusive os apêndices de entrada.

Considere I₀, os vértices de J que alcançam o. Todo r≠o que recebe de um filho de J tem de apontar ao pai, pois seus vizinhos externos também apontam para r e não existe sumidouro interno. Isso se propaga até o. Portanto fora de I₀ todos os arcos de J se afastam de o. Cada ponta de entrada de I₀ não trivial tem uma saída para fora de I₀ em J, pois não é folha-fonte de J. O próprio o tem tal saída pela ausência de sumidouro interno. Nenhum outro vértice de I₀ tem essa propriedade.

Escreva s para o número de internos de J fora de I₀. Para x em J seja tₓ o número de folhas-fonte nos apêndices ligados a x, com tₓ=0 na ausência deles. Seja F a soma dos tₓ. Na raiz o, a arborescência I é I₀ acrescida de todos os apêndices ligados aos seus vértices. Consequentemente

    k = número de pontas de entrada de I₀ com tₓ=0 + Σ_{x em I₀} tₓ,
    E = Σ_{x em J fora de I₀} max(0,tₓ−1).

Conta-se o como única ponta de entrada de I₀ se I₀ for trivial. A segunda fórmula agrupa x com os apêndices ligados a ele, formando uma das componentes C da primeira parte. O número a é s+1 se I₀ for trivial e s+k₀+1 caso contrário, onde k₀ conta as pontas de entrada de I₀. Todos esses parâmetros dispensam informações sobre o torneio.

## Consequências

1. Para I₀ não trivial basta s+1≥max(F,2F−2). De fato, se u das F folhas-fonte se ligam fora de I₀, então k≤k₀+F−u e E≤max(0,u−1). Para I₀ trivial basta s≥max(F,2F−2) pela mesma estimativa com k₀=1. Em particular, em qualquer caso, apêndices com uma única folha-fonte em cada interno externo não aumentam E.
2. Sob a exclusão do coração de quatro de R4.H2, **até duas folhas-fonte bastam sem restrição em s**. Se I₀ for trivial e s≤1, J tem no máximo dois internos. Esses internos formam um conjunto conexo. Fora dele, as folhas-sumidouro têm entrada um e os apêndices têm saída um, sem arestas entre os dois grupos. Amplie o conjunto conexo a quatro vértices por adjacência, preservando essa separação. Isso é o coração excluído. Se I₀ for trivial e s≥2 vale o item 1. Se I₀ não for trivial, resta apenas s=0. Neste caso o tem uma folha-sumidouro própria. Um ramo entrante em o contém uma folha-sumidouro e tem tamanho no máximo n/2. Se houver outra folha-sumidouro além da própria fora desse ramo, aplica-se o corte simples. No caso contrário o tem uma única saída, para sua folha própria. Ao remover o e a folha, sobram pelo menos duas componentes, pois o ramo escolhido tem tamanho no máximo n/2<n−2. Coloque o no pivô e a folha em uma saída dele, que existe por forte conexidade. As componentes restantes cabem nas pelo menos 2n−7 entradas do pivô. De fato uma componente de tamanho t custa max(1,2t−2) pela indução. A soma dos custos é no máximo 2(n−2)−3, pois as economias frente a 2t são de um nos casos unitários e dois nos demais, e n−2≥3. Todas as ligações apontam para o pivô.

## Limitação

Com muitos apêndices concentrados, a reserva para as componentes pode ultrapassar a cota. Por exemplo, tome uma estrela de saída com raiz o, três filhos internos e sete folhas-sumidouro por filho. Acrescente quatro folhas-fonte a cada filho interno. Na raiz o temos a=4, k=1 e E=9. A conta falha por larga margem. Este é apenas um limite do teste nesta raiz. Não é um contraexemplo à conjectura ou às demais reduções. A prioridade é permitir que os predecessores de um filho x sejam tomados entre posições que não são vencidas pelo pai de x, economizando a reserva para irmãos.

## Limite mesmo com mudança de raiz e reversão

[check.py](check.py) verifica uma árvore de 61 vértices. Um centro aponta para cinco filhos, cada um recebe quatro folhas-fonte e aponta para sete folhas-sumidouro. Cada filho tem entrada cinco e saída sete, portanto teria de estar no coração de quatro. Há cinco deles e assim o coração não existe. São 55 folhas e seis internos, satisfazendo os requisitos numéricos de R4.H2. Testando todas as raízes, o mínimo de k+2E−a é 23 na direção original e 30 na inversa. As 122 contagens estão em roots.jsonl. A falha é só do critério. Não foi especificado um torneio.

## Quando falta uma posição

No teste geral, suponha k+2E=a+1, que o prefixo de r₀=c+k−1 posições caiba no torneio e que a imersão de T falhe. Fixe uma ordem mediana. **Toda cópia de I no prefixo ocupa exatamente suas c posições finais.**

De fato, para cada cópia a extensão da árvore ampliada deve falhar. Com m=n+E e N=2n−2 temos N=2m+r₀−c−a−2. Logo todas as desigualdades de contagem do [lema de extensão](README.md) são igualdades. O prefixo termina com exatamente c ocupadas, todas do núcleo. Cada posição vazia do prefixo precisa ser contada diretamente, pois já se gastou r₀−c na conta. Nenhuma pode pertencer a uma janela usada para contar vazias posteriores. Reciprocamente, todo vértice de I sem filho sainte precisa estar numa dessas janelas, pois se usou integralmente a cota de posições ocupadas fora do conjunto de ativos.

Se houver lacuna no prefixo, não pode haver um ocupado antes da última lacuna. Caso contrário, tome o último ocupado antes dela. É uma âncora, pois uma janela que contivesse esse ocupado também conteria a lacuna. A âncora vence a posição seguinte vazia pela propriedade mediana. Teria colocado ali um filho, pois todos os filhos externos são colocados depois do pai e a posição seguinte ficou livre. Contradição.

Em particular, quando k≥2 basta obter duas cópias com conjuntos de imagens diferentes no prefixo. Também basta uma cópia na qual a posição ocupada mais à esquerda não seja de uma âncora, desde que haja alguma âncora. Com efeito, o não ativo mais à esquerda precisaria estar numa janela iniciada num ativo anterior, o que é impossível. Esta última condição funciona também para k=1.

**Ganho estrutural.** Se algum vértice de I tem entre seus filhos entrantes tanto uma ponta quanto um interno de I, a igualdade k+2E=a+1 já basta para a imersão. Aqui k≥2. Suponha falha e execute o guloso invertido do Teorema 12 de trás para a frente no prefixo, escolhendo a ponta antes do interno entre esses filhos. Cada filho fica à esquerda de seu pai. Pela rigidez, a cópia usa exatamente as últimas c posições. Toda posição das k−1 lacunas iniciais perde para todo pai de ponta de I, pois do contrário substituir a ponta ali mudaria o conjunto de imagens.

Considere o primeiro interno de I da esquerda para a direita. Todos os seus filhos entrantes são pontas. As posições anteriores são as k−1 lacunas e b pontas, com b≤k−1, pois a ponta escolhida antes do interno no guloso invertido fica à direita de algum interno. A propriedade mediana no último vértice desse intervalo inicial exige b≥k−1. Logo há igualdade e mover esse primeiro interno para o começo preserva a quantidade de arcos à direita. Obtém-se outra ordem mediana, com o mesmo conjunto de posições no prefixo, para a qual a cópia existente inclui o primeiro lugar. Isto contradiz a rigidez, pois k−1>0. Assim, no limite de uma posição, basta examinar arborescências em que cada pai de ponta só tem pontas como filhos entrantes.
