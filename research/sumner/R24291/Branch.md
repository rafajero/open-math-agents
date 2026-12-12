# R24291 · Ramificações em árvore

**Prova informal.** Seja A uma arborescência orientada para a raiz. Os centros formam uma árvore enraizada arbitrária. Cada ligação filho–pai entre centros tem exatamente duas arestas, ambas dirigidas para o pai, com um interno próprio. Em cada centro são permitidos ainda braços livres de comprimentos arbitrários ≥3, dirigidos para ele. As peças só se encontram nos centros indicados. Cada centro recebe ao menos dois ramos, contando juntos braços livres e ligações vindas de centros filhos. A raiz é um centro.

Se t é a ordem de A e e o número de centros com pelo menos um centro filho, A cabe em todo torneio de ordem t+e **com a raiz em qualquer vértice de grau máximo de entrada**. Em particular e≤B−1 se B é o número de centros. Uma aranha terminal custa zero. O resultado complementa [Argument.md](Argument.md), que permite distâncias arbitrárias ≥2 numa cadeia dirigida, mas usa uma raiz final de ordem mediana.

## Oferta

Fixe como imagem da raiz um vértice z de entrada máxima. Escreva O para suas saídas e I para suas entradas no torneio. Então |O|≤|I|. Se y∈O, comparar os graus de entrada de y e z dá

    D(y) := d⁺_I(y) ≥ 1+d⁻_O(y).

Em particular em todo conjunto não vazio de q vértices de O algum tem D≥1+⌊q/2⌋, pela média. Na lista de O em ordem crescente de D, a posição q, numerada a partir de um, satisfaz essa mesma cota. No máximo 2j+1 elementos têm D≤j+1.

## Braços livres

Seus comprimentos são l₁,…,lₖ e sua soma é S. Para empregar u posições de O, com u≤Σ(lᵢ−1), use um conjunto qualquer de u posições. Encha as capacidades lᵢ−1 sucessivamente até totalizar u. Descarte capacidades não usadas e percorra em ordem inversa as porções positivas obtidas. Apenas a primeira pode ter tamanho menor que dois.

Para uma porção r, sejam j as porções posteriores e p a soma delas, com p≥2j. Num caminho hamiltoniano das r+p posições ainda disponíveis, os últimos p+1 vértices são fins possíveis de segmentos consecutivos de tamanho r. Algum vence pelo menos j+1 posições de I pela oferta. Separe o segmento correspondente, processe as j porções posteriores e escolha na volta uma saída ainda livre em I para o fim. Por enquanto só se gastou em I uma posição por porção. Pode-se adiar o preenchimento dos braços até depois de outras reservas. Havendo posições suficientes de I, complete cada caminho inserindo os vértices necessários por Rédei. O último continua em I, pois cada novo vértice também está em I. Braços vazios usam caminhos hamiltonianos inteiramente em I.

Se não há centros filhos, o torneio tem S+1 vértices. Tome u=|O|≤S/2≤Σ(lᵢ−1). Os braços acima usam ao todo S−u posições de I, exatamente as disponíveis. Isso prova a base.

## Passo indutivo e blocos puros

Suponha g≥1 centros filhos. Para cada um, escreva Mᵢ para a ordem da subárvore enraizada nele, acrescida do seu custo indutivo. Temos Mᵢ≥7, pois toda subárvore contém um centro terminal com pelo menos dois braços de comprimento ≥3. Escreva K=ΣMᵢ. Fora de z há exatamente

    K+g+S+1

posições, contando uma por ligação para os internos e uma de folga no centro atual. A meta em cada bloco é obter Mᵢ posições para a hipótese indutiva com raiz y de entrada máxima local, além de uma posição distinta w com y→w→z.

* **Bloco puro em I.** Em quaisquer Mᵢ+1 posições de I, tome y de entrada máxima local. Se y vence algum w no bloco, retire w, preservando a maximalidade de y. Se y é sumidouro, use-o como w e escolha y novamente no restante, de entrada máxima local. Aplique a indução.
* **Bloco puro em O.** Em Mᵢ posições de O aplique a indução com y de entrada máxima local. A escolha de w em I será feita pela contagem abaixo.

Fixe uma ordem arbitrária dos g blocos. Destine a O o maior prefixo cuja soma de Mᵢ não exceda |O|. Chame de s o número de posições de O que sobram. Reserve para essas sobras as s primeiras posições na lista de D crescente. Particione o restante da lista, na ordem, nos blocos puros de O com os tamanhos indicados. Para o bloco com j blocos puros anteriores, sua raiz y satisfaz

    D(y) ≥ 1+⌊(s+6j)/2⌋ = 1+⌊s/2⌋+3j.

Com efeito há pelo menos s+6j posições anteriores ao bloco. A oferta é avaliada no I original.

### Todos os blocos foram destinados a O

Temos |O|=K+s e assim 2s≤S+1+g−K≤S. Para os braços use u=max(0,s−1) posições dentre as s sobras, deixando no máximo uma sem uso. Como u≤S/2, as capacidades bastam. O número de porções positivas é no máximo ⌈u/2⌉=⌊s/2⌋. Reserve primeiro as saídas dessas porções em I pelo argumento dos braços. Escolha então os w dos blocos puros de O na ordem da lista. Após j escolhas há no máximo ⌊s/2⌋+j posições impedidas, menos do que D(y). Por fim complete os braços em I. A única perda possível foi uma posição em O, coberta pela folga.

### Resta algum bloco

Seja M o tamanho indutivo do primeiro bloco restante. Temos s<M. Se s≤1, abandone as s sobras. Escolha os w dos blocos puros de O na ordem da lista, possível pois D(y)>j. Todos os outros blocos e braços cabem inteiramente em I pelo orçamento.

Suponha s≥2. Ao escolher os w dos blocos puros de O, preserve ao menos uma saída livre em I para cada uma das s sobras de O. Antes da escolha com j anteriores, uma sobra ameaçada, com apenas uma saída ainda livre, tinha D≤j+1 originalmente. Há no máximo 2j+1 dessas sobras. Assim as j posições ocupadas e as últimas saídas ameaçadas impedem no máximo 3j+1 posições. A raiz atual vence pelo menos 3j+2 posições de I. Isto prova a preservação por indução.

## Único bloco misto

Denote por J as posições ainda livres de I. Junto das s sobras temos pelo menos M+2 posições, além das necessárias aos demais blocos e braços em I. Todo vértice das s sobras vence algum vértice de J.

Escolha um conjunto P de M+1 posições contendo as s sobras, completado por posições de J. Há uma posição adicional de J fora de P. Tome y de entrada máxima em P.

1. Se y vence algum w∈J, use esse w como interno da ligação. Se w∈P, retire-o. Caso contrário retire de P um vértice vencido por y, ou qualquer outro se y for sumidouro em P. Em ambos os casos y continua com entrada máxima nas M posições restantes.
2. Caso contrário y∈J é sumidouro de J. Troque y em P pela posição adicional de J e tome y' de entrada máxima no novo conjunto. Se y'∈J, ele vence y e pode usar w=y. Se y' está em O, ainda vence algum w∈J. Aplique a mesma retirada do item 1 ao novo conjunto com y' e w.

Aplique a hipótese indutiva nas M posições resultantes. Entre as s sobras iniciais perdeu-se no máximo uma, pois ambos os conjuntos de M+1 posições continham todas elas e a retirada final apaga um único vértice. Toda posição de J não usada continua disponível, inclusive a eventualmente trocada. Os blocos restantes usam Mᵢ+1 posições cada um em I e os braços usam S, pois a perda em O foi coberta pela única folga. Conclui-se a indução.

## Alcance

A indução acima exige que a própria raiz seja um centro e só trata separações de duas arestas entre centros. No uso pela [construção de R24289](../R24289/Directed.md), a raiz local não precisa ser fixada externamente, pois o pai externo aponta para todas as posições do bloco. A soma de custos E ainda deve satisfazer 2E+1≤a. Este é um lema auxiliar para R4.H2. A recorrência para distâncias maiores em topologia arbitrária continua pendente.
