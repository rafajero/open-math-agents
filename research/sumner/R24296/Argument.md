# R24296 · Cortes entre pais e deslocamentos sucessivos de folhas

**Prova informal auxiliar para a frente 1 de R4.H2.** Conservamos a indução em ordens menores, n ≥ 10 e o torneio G de ordem 2n−2 com um pivô v de saída quatro. Usamos a não absorção para uma folha-sumidouro, que garante um sucessor comum de v e cada outro vértice. Vale o dual por reversão. A prova combina a rigidez de R24295/TripleReserve, a troca de Cut.lean e a imersão de florestas pela indução. Não prova a frente inteira.

**Caso fechado por escrito.** Sem folhas-fonte, basta que todo vértice não adjacente como pai a uma folha-sumidouro receba no máximo um arco. Em particular, basta que toda ramificação de grau não orientado pelo menos três seja pai de folha. A prova abaixo também admite algumas ramificações com várias entradas sem folha própria.

## Sete passos

1. **Escolher a poda.** Sejam L três folhas-sumidouro de T, P o conjunto de seus pais e S = T−L. Escolha um conjunto A de vértices de S que contenha pelo menos um pai selecionado. Todo arco da fronteira em S deve sair de A e chegar a P fora de A. Cada pai selecionado dentro de A deve contribuir exatamente uma folha de L. Os pais externos podem se repetir. Escreva m = |A|.

2. **Obter uma reserva comum.** Suponha que T não se imerge. Escreva Q = N⁺(v), I = N⁻(v). A indução imerge S em I, pois |I| = 2n−7 ≥ 2(n−3)−2. Fixe uma cópia f. Todos os pais em P têm exatamente o mesmo par de saídas livres {v,q} com q em Q. Com efeito, cada lista contém v e uma cor, e Hall só pode falhar na família das três folhas. Assim

       R₀ = V(G) ∖ (f(S) ∪ {v,q})

   tem n−1 elementos e todos vencem todas as imagens de P. São os n−4 ordinários livres mais três cores.

3. **Usar já a reserva.** Se 2m−2 ≤ n−1, reimerja A inteiro em R₀ pela indução, com o caso unitário imediato. As arestas de fronteira permanecem válidas. Para cada pai interno selecionado, sua imagem nova vence a imagem antiga, agora livre, que recebe sua folha retirada. Restam no máximo duas folhas de pais externos, que usam v e q. Isto contradiz a falha. Esta é a versão com ganho de três posições sobre a reserva apenas de ordinários.

4. **Ampliar a reserva.** Considere todas as folhas-sumidouro originais de T ainda em A cujo pai também está em A. A partir de R₀, sempre que f(r) vence alguma posição já incluída e r é pai de uma dessas folhas w, acrescente f(w). Repita até estabilizar em R. Toda posição de R pode ficar livre mediante deslocamentos somente das folhas consideradas, deixando intactas as demais imagens e sem usar v ou q. De fato, ao incluir f(w) pela primeira vez, torne livre a posição anterior que f(r) vence e desloque w para lá. O encadeamento usa inclusões estritamente anteriores e por isso ainda não moveu w. Não se exige liberar todas as posições ao mesmo tempo.

5. **Reaplicar a rigidez.** Toda posição x de R vence todas as imagens originais de P. Do contrário, após liberar x, uma das três folhas poderia usar x e as demais usariam v e q. Esta prova continua válida quando os deslocamentos usam cores. Para cada pai interno r com folhas consideradas, ou todas as imagens dessas folhas entraram em R ou f(r) perde para R inteiro. Neste segundo caso f(r) está fora de R, pois a construção só acrescenta imagens de folhas. Em particular, nenhum pai selecionado acrescenta posições.

6. **Reimergir a peça reduzida.** Para cada pai interno não selecionado com kᵣ ≥ 1 folhas consideradas, chame-o de alcançado se as imagens delas entraram em R. Ponha a = soma de kᵣ sobre os alcançados e b = número dos demais. Temos |R| = n−1+a. Retire de A uma folha de cada um dos b pais e reimerja os m−b vértices restantes em R, se

       2m−2 ≤ n−1+a+2b.

   A peça reduzida contém um pai selecionado e tem ordem menor que n. A indução, ou a escolha trivial para ordem um, se aplica. Use a cópia original fora de A, sem executar os deslocamentos auxiliares. R é disjunto dessa parte fixa, e todas as arestas de fronteira são preservadas. Cada uma das b folhas retiradas e cada folha de L com pai interno podem usar a posição original do respectivo pai, pois essas posições são distintas, ficam fora de R e perdem para R inteiro. Complete as folhas externas em v e q. Segue a contradição.

7. **Eliminar a dependência da cópia.** Cada pai interno não selecionado contribui kᵣ se alcançado e 2 caso contrário. Basta portanto a condição puramente estrutural

       2m−2 ≤ n−1 + Σᵣ min(2,kᵣ),

   com a soma sobre os pais internos não selecionados. A condição do passo 3 é a versão sem a soma. Os passos 4 a 7 são uma extensão escrita.

## Consequências para um ou dois cortes

Chame de marcado todo pai de folha-sumidouro original, mesmo que não selecionado na poda. Remova uma ou duas arestas da árvore e tome uma componente C com pelo menos um marcado p. Cada aresta de fronteira deve apontar de C para um marcado externo. Suponha que existam duas folhas externas que permitam selecionar todos os marcados da fronteira externa. Com duas arestas isso é automático, pois uma mesma posição externa adjacente duas vezes a C daria ciclo. Com uma aresta, basta haver ao menos duas folhas-sumidouro externas, uma do marcado na fronteira.

Selecione essas duas folhas e uma de p. Toda folha-sumidouro de qualquer marcado interno está em C, pois o extremo externo de uma aresta cortada é um pai. Assim m = |C|−1. Escreva kᵣ para o total de folhas-sumidouro de r em T. Segue a imersão se

    2|C| ≤ n+3 + Σ_{r marcado em C, r≠p} min(2,kᵣ).

Pode-se escolher p minimizando min(2,kₚ). Logo a falha exige desigualdade estrita no sentido oposto para todas essas escolhas. Sem a soma, cada lado assim isolado precisa conter mais de (n+3)/2 vértices. Com duas arestas, a mesma restrição vale para a componente entre os cortes. Em particular, ao isolar de ambos os lados um trecho com pais, não é preciso que esses pais sejam terminais.

## Orientação em torno de um centroide

Suponha ainda as conclusões residuais anteriores de ausência de sumidouros internos e de pelo menos cinco folhas em cada pai terminal. Um pai terminal é um vértice cujos sucessores são todos folhas-sumidouro. Seja K a menor subárvore não orientada contendo todos os marcados, com pelo menos dois deles. Dê a cada vértice de K peso um mais o tamanho dos ramos externos ligados a ele. Os pesos somam n. Tome um centroide ponderado, isto é, um vértice de K cuja remoção deixa cada componente com peso ≤ n/2. Existe, pois podemos avançar sempre para o lado de peso maior que n/2, sem voltar. Enraíze K nesse vértice.

Para cada arco x → r de K com r marcado, o lado C de x após o corte contém algum marcado pela minimalidade de K. O lado de r contém ao menos duas folhas-sumidouro. De fato, se r for terminal, há pelo menos cinco. Se não for, algum sucessor não folha inicia um caminho dirigido até outra folha-sumidouro, pois não há sumidouros internos. O caminho permanece no lado de r e a folha final tem outro pai. Assim se aplica a condição de um corte. Em caso de falha, o lado de x tem peso maior que (n+3)/2, com o reforço da soma acima. Portanto x é necessariamente o vizinho de r na direção da raiz.

Em particular, em K cada marcado recebe no máximo uma aresta, o marcado na raiz não recebe nenhuma, e toda aresta entre marcados aponta para longe da raiz. Todo terminal é uma ponta de K, pois não tem saída em K e tem grau em K pelo menos um. Reciprocamente, uma ponta que recebe sua aresta é terminal, pois toda saída para um não folha leva a outro marcado e teria de passar por K. Uma ponta que envia a sua aresta pode ter predecessores fora de K. A afirmação não exige que seja fonte em T.

## Caso fechado sem folhas-fonte

Suponha que todas as folhas sejam sumidouros. O núcleo obtido ao apagar as folhas é uma árvore. Se tiver pelo menos dois vértices, todas as suas pontas são pais de folhas, pois antes da poda eram internas. Assim o núcleo coincide com K. Se houver só um pai, o núcleo só pode ter um vértice e T é uma estrela de saída. A estrela cabe por média dos graus de saída.

Pelo corte, em qualquer falha cada pai tem grau de entrada no máximo um em K e portanto também em T. Se os demais vértices também têm entrada no máximo um, a soma dos graus de entrada é n−1, logo existe uma única fonte e todos os outros recebem exatamente um arco. T é uma arborescência de saída. Isso já contradiz a exclusão de coração de quatro vértices em H2. Basta tomar quatro vértices conexos incluindo a fonte, enumerados a partir dela, e incluir todos os demais no conjunto A da definição oficial. Alternativamente vale o Teorema 12 de Dross e Havet, como em R24289/Directed.md. Em particular, se todos os vértices de grau não orientado pelo menos três são pais, os internos restantes têm grau dois e, pela exclusão anterior de sumidouros internos, recebem no máximo um arco. Este caso está fechado sob as hipóteses da frente.

**Extensão quantitativa.** Ainda sem folhas-fonte, sejam h o número de pais distintos e M a soma de max(0,d⁻(z)−1) sobre os vértices que não são pais. Basta

    h ≥ 2M−1.

De fato, supondo falha, toda contribuição positiva para o excesso de entrada vem dos não pais. O caso M = 0 foi tratado acima. Se M > 0, escolha uma fonte de T a partir da qual se chega por caminho dirigido a um vértice z de entrada pelo menos dois. Basta partir de z e seguir predecessores até uma fonte. Enraíze T nessa fonte. Para cada vértice w conte os filhos que enviam arco a w. O excesso dessa contagem sobre um, tomado com parte positiva, é no máximo o excesso de entrada de w. Em z economiza-se uma unidade, pois o vizinho rumo à raiz envia arco a z.

Logo a soma dos excessos dos filhos entrantes é no máximo M−1. O número de vértices com algum filho para o qual enviam arco é pelo menos h, pois cada pai tem uma folha e a raiz não é folha. Pelo critério escrito da [R24289](../R24289/Directed.md), basta que esse número seja pelo menos o dobro da soma dos excessos mais um. A desigualdade acima garante exatamente isso. Esta extensão usa a reconstrução pela arborescência equivalente, ao passo que o caso M = 0 dispensa referências externas. Se o caminho escolhido contiver j vértices de entrada pelo menos dois, o mesmo argumento dá o teste h ≥ 2(M−j)+1.

**Também com folhas-fonte.** Se h ≥ 2, seja Mₖ a soma dos excessos de entrada em K só nos vértices não pais e s o número de folhas-fonte em T. Basta h ≥ 2(Mₖ+s)−1. Com efeito, cada componente externa a K, exceto as folhas-sumidouro isoladas, aponta inteiramente em direção a K. Uma aresta no sentido contrário levaria por caminho dirigido a uma folha-sumidouro cujo pai estaria fora de K. Em cada componente dessas com t folhas-fonte a soma dos excessos internos, contando apenas seus próprios vértices, é t−1 pela soma dos graus de entrada. O arco de ligação aumenta em no máximo um o excesso no ponto de K. Pelo corte, no próprio K só os não pais podem ter excesso. Assim o excesso total é no máximo Mₖ+s. Se positivo, o argumento do caminho a partir de uma fonte continua valendo, inclusive quando a raiz é folha-fonte, pois ela não é folha-sumidouro. Se nulo, aplica-se o argumento da arborescência.

## Limite e próximo passo

A condição deixa escapar uma parte central muito grande com poucos pais. Por exemplo, com uma única ligação dirigida longa entre dois marcados, o corte na entrada do último pai pode deixar quase toda a árvore do lado do primeiro. É apenas um limite do critério, sem pretensão de produzir um contraexemplo de H2. A ampliação só contabiliza deslocamentos de folhas porque suas posições originais podem ser liberadas sem alterar as imagens dos pais. O passo seguinte é liberar posições de ramos inteiros mantendo os extremos da fronteira, ou substituir 2m−2 por uma cota de imersão específica da peça reduzida.

## Formulação por caminhos alternantes

A ideia da coordenação permite usar qualquer cópia de T menos uma única folha-sumidouro, em G inteiro. Fixe as imagens dos não removíveis, considerando removíveis todas as folhas-sumidouro originais. Na cópia parcial marque o pai da folha faltante. Sempre que um pai já marcado nesse procedimento vence a posição de uma folha ocupada, marque também o pai dessa folha. Denote por P* o conjunto obtido. Este conjunto pode ser menor que o conjunto de todos os pais.

Qualquer elemento de P* pode ser o pai faltante, mantendo inalterado o conjunto de posições livres. Basta seguir um caminho simples desde o pai inicial e em cada passo dar a posição da folha do pai seguinte ao pai atualmente em falta. Assim, se não há imersão, todos os n−1 livres vencem todas as imagens de P*. As posições de folhas de pais fora de P* também vencem todas as imagens de P*, pela definição do fechamento.

Tome uma parte C contendo ao menos um pai de P*, com todas as arestas de fronteira orientadas de C para pais de P* fora de C. Coloque a falta dentro de C por alternância. Remova em C uma folha de cada pai de P*, incluindo a já faltante. Basta

    2|C|−2 ≤ n−1 + 2|P* ∩ C| + Σ_{r pai em C fora de P*} kᵣ.

De fato, reimerja a parte reduzida nos n−1 livres mais as posições das folhas internas de pais fora de P*. Essas últimas não mudaram no caminho alternante. As posições antigas dos pais internos de P* recebem uma folha cada. Isso funciona para qualquer número de arestas de fronteira com os extremos exigidos. Na cópia da poda tripla, insira duas das três folhas em v e q. O pai faltante vence ambas as posições, de modo que P* inclui simultaneamente os três pais selecionados, mesmo em caso de repetição.

O ganho de uma quarta fronteira depende de atingir um quarto pai na mesma cópia. Se não se chega a ele, todas as posições de suas folhas vencem P*, mas não ficam disponíveis para uma reimersão quando ele está fora da parte movida. Esse é o limite da ampliação por alternância.
