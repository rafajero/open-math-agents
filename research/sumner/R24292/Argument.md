# R24292 · Ligações dirigidas de comprimento variável

**Lema auxiliar, prova informal.** Considere a família de [R24291](../R24291/Branch.md) com as ligações entre centros agora de comprimentos arbitrários d≥2. Os centros formam uma árvore enraizada, todas as arestas apontam para a raiz e as ligações só se encontram nos centros prescritos. Cada centro recebe ao menos dois ramos, entre ligações de centros filhos e braços livres de comprimento ≥3. Seja t a ordem da árvore subdividida e e o número de centros com pelo menos um centro filho a distância **dois**. Em qualquer torneio de ordem t+e, a árvore admite imersão com a raiz em qualquer vértice de entrada máxima. Em particular, se todas as distâncias forem ≥3, a imersão é geradora.

## 1. Cauda livre

Num torneio de M+k posições, M≥1 e k≥0, há um conjunto de M posições com um vértice y de entrada máxima nele, seguido por um caminho dirigido de k arestas a partir de y nas demais posições. Para k=0 basta escolher y. Para k>0 tome a de entrada máxima global e chame de U suas r saídas. Se r≥k, retire k saídas. A entrada de a permanece máxima e basta percorrer as retiradas num caminho hamiltoniano de Rédei, começando após a. Se r<k, reserve a seguido de um caminho hamiltoniano em U, possivelmente vazio. O restante domina a e tem M+(k−r−1) posições. Aplique a recursão e concatene.

## 2. Cauda com fim em I

Sejam O e J disjuntos. Suponha que toda posição de O vença alguma de J. Tome um conjunto P de M+k posições contendo todo O e completado por pelo menos duas posições de J, com M≥1 e k≥2. É possível realizar o item 1 com fim em J, usando todas as posições de O e podendo trocar uma posição de P∩J por outra de J.

Tome a de entrada máxima em P e U suas r saídas em P. Se r=0 e a∈J, reserve a como fim e use o item 1 com k−1 no restante, que domina a. Se r=0 e a∈O, existe w∈J fora de P vencido por a. Substitua qualquer posição de P∩J por w, reserve a,w como fim e use o item 1 com k−2 no restante, que domina a. Suponha r>0.

**Escolha do caminho.** Se U contém alguma posição de J, separe uma delas b e escreva V=U∖{b}. Senão tome V=U e separe como b uma posição de P∩J diferente de a, que então vence a. Tome um caminho hamiltoniano de V, preferindo terminar em J. Quando V for vazio ou o caminho terminar em J, insira b∈U∩J por Rédei obtendo um caminho de U com fim em J.

No outro caso o fim x está em O e vence algum w∈J. Necessariamente w∉V. Se w estivesse no caminho, o sufixo a partir de w formaria um ciclo. Esse ciclo pode ser ampliado enquanto o predecessor imediato do sufixo receber um arco do ciclo. Com efeito, o predecessor aponta para o primeiro vértice original do sufixo, logo pode ser inserido numa transição apropriada do ciclo. Cada inserção conserva um ciclo sobre um sufixo do caminho original. Quando o prefixo se esgotar ou seu último vértice dominar o ciclo, abra o ciclo para terminar em w e concatene o prefixo. Isto contradiz a escolha do caminho.

Se w∈P e b∈U, reinsira b no caminho. O fim agora é b ou x. No segundo caso w pode ser b, mas então bastaria anexar b diretamente para terminar em J. Portanto, quando w∈P obtemos sempre um caminho em todo U com fim em J ou com fim x seguido por w∈(P∩J)∖U. Quando w∉P, mantenha o caminho em V e descarte b, substituindo-o por w. A única posição descartada pertence a J.

**Conclusão.** No primeiro caso, com caminho em todo U terminando em J, se r≥k retire suas k últimas posições e preceda esse segmento por a, ainda de entrada máxima. Se r<k reserve a seguido de todo U como sufixo de tamanho h=r+1≤k. Aplique o item 1 com M e k−h nas demais posições e concatene, pois todas vencem a.

No caso de fim x seguido por w, chame de Q o caminho antes de w. Para w interno temos Q em U inteiro. Para w externo temos Q em V e b foi descartado. Em ambos os casos as posições disponíveis fora de a, Q e w vencem a.

* Se Q tem pelo menos k−1 posições, retire as últimas k−1 e w. A entrada de a no conjunto de M posições restantes caiu em no máximo uma unidade em relação a P. As remoções em P foram k−1 saídas e uma posição de J, a saber w ou b. Se a deixou de ter entrada máxima, um novo máximo y necessariamente empatava com a em P e não perdeu entrada alguma. Logo y vence todas as saídas retiradas, podendo preceder o mesmo segmento, pois k−1≥1.
* Se Q tem menos de k−1 posições, reserve a, Q e w como sufixo de tamanho h≤k. As demais posições vencem a. Use o item 1 com M e k−h nelas e concatene.

Para k=1, escreva I=J. Com O vazio, o item 1 basta. Para k=1 com mistura, basta **uma** posição extra em I. Tome P com M+1 posições contendo todo O e deixe uma posição de I de fora. Escolha a de entrada máxima em P. Se a não vence nenhuma posição de I, então a∈I é sumidouro de I. Troque a em P pela posição externa e tome novo máximo. Ele vence algum w∈I, pois se pertence a I vence o antigo a, e se pertence a O vale a hipótese. Assim em qualquer caso temos um máximo de P que vence w∈I. Retire w se estiver em P. Caso contrário retire de P uma saída do máximo, ou qualquer outro vértice se o máximo for sumidouro em P. A maximalidade se conserva e w é a cauda. Perdeu-se no máximo uma posição de O.

## 3. Indução nos centros

Fixe z de entrada máxima no torneio. Sejam O as saídas de z, I as entradas de z, D(x) o número de saídas de x em I. Temos |O|≤|I| e, para x∈O,

    D(x) ≥ 1 + d⁻_O(x).

De fato basta comparar as entradas de x e z. Em qualquer conjunto de q≥1 posições de O, alguma tem entrada interna ≥⌊q/2⌋ pela média. Na lista de O em D crescente, a posição q a partir de 1 tem D≥1+⌊q/2⌋.

Para os braços livres com soma de comprimentos S, pode-se usar qualquer u≤S/2 posições de O, reservando inicialmente até ⌈u/2⌉ saídas distintas em I e completando no fim com posições arbitrárias de I. Relembremos a prova de R24291. Preencha sucessivamente as capacidades comprimento menos um com u unidades, suficientes pois a capacidade total é pelo menos S/2. Percorra as porções positivas em ordem inversa, de modo que só a primeira possa ter tamanho inferior a dois. Para a porção r com j porções posteriores de soma p≥2j, um caminho hamiltoniano nas r+p posições restantes tem p+1 possíveis fins de segmentos consecutivos de tamanho r. Algum vence ao menos j+1 posições de I. Reserve o segmento, processe as porções posteriores e na volta escolha uma saída ainda livre em I para esse fim. Ao completar um braço por inserções de posições de I num caminho dirigido, o último permanece em I. Braços só de I usam Rédei. Se não houver centros filhos, tome u=|O|≤S/2 e isto encerra a base.

Para os g≥1 centros filhos, denote por Mᵢ a ordem da respectiva subárvore mais seu custo indutivo, por kᵢ=dᵢ−1 o número de internos da ligação e por Lᵢ=Mᵢ+kᵢ−1. Cada Lᵢ≥Mᵢ≥7 pela existência de um centro terminal com dois braços. Fora de z há

    ΣLᵢ + g + S + ε

posições, com ε=1 se algum kᵢ=1 e ε=0 nos outros casos. Um bloco puro de I usa Mᵢ+kᵢ posições pelo item 1. Um bloco puro de O usa Lᵢ posições pelo item 1 com cauda kᵢ−1 e terá o último interno escolhido em I. Em ambos os casos a indução usa as Mᵢ posições com raiz no máximo local indicado.

Destine a O o maior prefixo dos blocos, em ordem arbitrária, cuja soma de Lᵢ caiba em O. Sejam s as sobras. Reserve as s primeiras posições na lista de D e distribua as demais na ordem pelos blocos desse prefixo. Com j blocos anteriores, o fim x da cauda em O tem

    D(x) ≥ 1 + ⌊(s+6j+1)/2⌋ = 1 + ⌈s/2⌉ + 3j.

Se o prefixo inclui todos os blocos, então 2s≤S+g+ε−ΣLᵢ≤S. Use todas as s sobras nos braços e reserve primeiro suas até ⌈s/2⌉ saídas. Na ordem da lista, cada x ainda vence uma posição livre de I para terminar sua ligação. Complete os braços e descarte a eventual folga.

Se algum bloco ficou fora do prefixo, escolha os últimos internos dos blocos puros de O na ordem indicada, protegendo uma saída livre de cada sobra. Quando s=0 basta D(x)>j. Se s≥1, toda sobra que tem só uma saída livre tinha D≤j+1 no início. São no máximo 2j+1 sobras assim pela cota da lista. Evitar essas últimas saídas e as j posições já ocupadas impede no máximo 3j+1 escolhas, abaixo de D(x)≥3j+2.

Para o primeiro bloco restante escreva M,k,L sem índices. Temos s<L. Se s=0 todos os blocos restantes cabem em I. Caso contrário tome como O local as s sobras e como J todas as posições livres de I. Escolha P de tamanho M+k contendo as sobras e complete com posições de J. Há pelo menos duas posições de J em P porque s<M+k−1. Para k=1, ε=1 garante uma posição adicional de J fora de P. O item 2 fornece a cauda terminando em J e uma raiz local máxima para a indução. A única perda possível em O ocorre quando k=1 e é coberta por ε. Todas as posições livres de I, inclusive a eventualmente trocada, servem aos blocos puros de I e aos braços. Isso encerra a indução.

## 4. Consequência para Sumner

Pela redução da [R24291](../R24291/README.md), ao acrescentar quantidades positivas arbitrárias de folhas-sumidouro a H≥2e+2 vértices distintos desta árvore, a árvore final de ordem n cabe em todo torneio de ordem 2n−2. Com todas as ligações de comprimento ≥3 bastam dois pais distintos. Vale o dual global. É uma família suficiente para a conclusão de R4.H2, sem hipótese de semigrau no torneio. A prova não cobre árvores com orientações arbitrárias.
