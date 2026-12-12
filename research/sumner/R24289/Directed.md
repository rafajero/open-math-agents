# R24289 · Caminho dirigido e número de folhas

**Resultado principal desta frente.** Prova informal de uma condição suficiente para a conclusão de R4.H2, por aplicação do Lema 15 de François Dross e Frédéric Havet, [On the unavoidability of oriented trees](https://arxiv.org/pdf/1812.05167), seção 4, pp. 7–8, [versão publicada](https://doi.org/10.1016/j.jctb.2021.06.003). A prova explora a escolha da raiz no argumento do Teorema 4. Não requer a indução de Sumner, o grau quatro ou a não absorção. Não se reivindica prioridade bibliográfica.

Se uma árvore orientada D de n≥2 vértices e k folhas, contadas sem orientação, possui um caminho dirigido de d arestas e

    3k ≤ n+d+1,

então D mergulha em qualquer torneio de ordem 2n−2. O termo +1 utiliza a integralidade.

**Prova.** Para uma raiz r, sejam aᵣ(v) o número de filhos de v que enviam arco para v e bᵣ(v) o número de filhos que recebem arco de v. Escreva F(t)=t+max(t−1,0) e

    γ↓(r) = Σᵥ F(aᵣ(v)),       γ↑(r) = Σᵥ F(bᵣ(v)).

Estas são exatamente as quantidades da seção 4 do artigo. De fato, cada componente não trivial dos arcos que apontam para a raiz é uma arborescência de entrada. Sua contribuição em γ↓ é a soma do número de arcos e do número de folhas de entrada menos um. O segundo termo é Σᵥ max(aᵣ(v)−1,0) na componente, pois a soma dos graus de entrada é a ordem menos um. Vale o dual para γ↑.

A soma dos números de filhos é n−1. A soma dos excessos positivos sobre um é o número de vértices sem filhos menos um. Esses vértices são precisamente as folhas distintas de r. Separar os filhos em dois sentidos diminui em um esse excesso nas posições que têm ambos os sentidos. Logo, com m(r) contando os vértices com filhos nos dois sentidos,

    γ↓(r)+γ↑(r) = n+k−2−[r é folha]−m(r).

Se p→⋯→q é o caminho dirigido, mudar a raiz de p para q troca a relação pai–filho exatamente nas d arestas do caminho. Cada uma transforma um arco que se afasta da raiz em um arco para a raiz. Assim os aᵣ(v) apenas aumentam e o aumento total é d. Como F(t+1)≥F(t)+1, temos γ↓(q)≥γ↓(p)+d. Portanto

    γ↓(p)+γ↑(q) ≤ n+k−2−d.

Tome o mínimo de γ↓ sobre todas as raízes de D e da árvore reversa, o que equivale a admitir também γ↑. Esse mínimo é no máximo ⌊(n+k−2−d)/2⌋≤n−k−1, a última desigualdade seguindo de 3k≤n+d+1. Uma raiz minimizante tem grau de entrada zero na orientação escolhida. Caso contrário, avançar da raiz para um predecessor diminui γ↓ estritamente pela conta anterior com d=1. O Lema 15 dá imersão em todo torneio de ordem n+k−1+γ↓≤2n−2. Se a árvore foi revertida, aplique o resultado no torneio reverso e desfaça as duas reversões.

**Refinamento.** Na desigualdade 3k≤n+d+1 pode-se acrescentar ao lado direito [q é folha]+m(q), pela identidade exata. Também se pode usar [p é folha]+m(p) revertendo a orientação. O mesmo vale com d=0 e p=q. Em especial, se todo caminho considerado for curto, ainda é possível explorar centros com filhos nos dois sentidos.

## Contagem exata na arborescência equivalente

A coordenação propôs contar diretamente as folhas da árvore auxiliar A′ do Lema 15. O [Teorema 12](https://arxiv.org/pdf/1812.05167#page=5) usa o número de folhas de saída, portanto uma raiz com um único filho não é contada como folha de saída.

Fixe qualquer raiz. Escreva D₀ para o número de arcos em direção à raiz, b para o número de vértices com algum filho que aponta para eles e a para o número de vértices com algum filho para o qual apontam. O seguinte critério basta para a imersão em todo torneio de ordem 2n−2.

    a ≥ 2(D₀−b)+1.

Primeiro, se a raiz não é fonte, avance para um predecessor. O número D₀ diminui em um, b diminui em no máximo um, e a não diminui, pois um arco descendente torna-se ascendente. A condição se preserva e o processo termina numa fonte.

Para essa raiz fonte, cada componente não trivial C dos arcos em direção à raiz tem uma raiz própria cujo pai f está fora de C e aponta para ela. Denote por t o número de vértices de C e por l o número de suas folhas de entrada. Apague os arcos de C e transforme seus vértices, junto com l−1 vértices novos, em filhos de f, mantendo o arco já existente. A árvore A′ resultante é uma arborescência de saída. Cada f já tinha um filho ascendente, de modo que os vértices com filhos em A′ são exatamente os a que já tinham um filho ascendente. Somando l−1 nas componentes obtemos D₀−b, pela identidade de excesso de ramificação. Assim A′ tem ordem n′=n+D₀−b e n′−a folhas de saída. O Teorema 12 requer

    n′+(n′−a)−1 = 2n+2(D₀−b)−a−1 ≤ 2n−2.

Na construção gulosa do teorema, as posições reservadas aos filhos de f são conhecidas antes de escolher qual filho ocupará cada uma delas. Separe t+l−1 posições por componente C ligada a f. O dual do Teorema 12 permite imergir C ali. As posições excedentes recebem os novos vértices, e a ordem dos filhos de f é escolhida conforme essas imagens. Como no Lema 15, as escolhas feitas ao visitar cada pai determinam uma ordem válida dos seus filhos para todo o algoritmo. Descartar os novos vértices preserva os arcos ascendentes e recupera os descendentes.

O critério também vale com as orientações revertidas. Escrevendo U₀=n−1−D₀, os dois déficits Δ↓=2(D₀−b)−a e Δ↑=2(U₀−a)−b satisfazem

    Δ↓+Δ↑ = 3k−n−2−3m(r)−3[r é folha],

pois a+b=n−k+m(r)+[r é folha]. Basta um déficit negativo. Essa conta torna explícita a economia em vértices de filhos mistos.

## Aplicação a todas as orientações das ligações

**Conclusão incondicional para a família.** Sejam H≥2 centros em árvore, com cinco folhas-sumidouro por centro e nove internos por ligação. Permita orientações arbitrárias em todas as ligações. Temos n=15H−9 e k=5H. Se há caminho dirigido de pelo menos oito arcos, a primeira prova já dá a imersão.

Caso contrário, escolha um centro qualquer como raiz. Em cada ligação, algum dos nove internos aponta para seu filho, pois se todos os nove recebessem do filho haveria um caminho dirigido de nove arcos partindo do centro mais distante da raiz. Assim a≥H+(H−1)=2H−1, contando os próprios centros por suas folhas. Nenhum interno contribui para D₀−b, já que tem um único filho. As folhas próprias dos centros apontam para fora a partir do centro e não contribuem para esse excesso. Cada uma das H−1 ligações pode fornecer no máximo um filho que aponta para o centro mais próximo da raiz. Logo D₀−b≤H−1 e a≥2(D₀−b)+1. A segunda prova dá a imersão. Não se usaram a indução de Sumner, a redução da R24288 ou hipóteses sobre graus do torneio. O dual com folhas-fonte é imediato.

A mesma prova vale se cada centro tiver pelo menos uma folha-sumidouro própria e cada ligação pelo menos s≥1 internos, desde que 3k≤n+s+1. Havendo uma ligação na qual todos os internos recebem do filho, aplique o critério com d≥s. No caso restante vale a contagem de a. O resultado é auxiliar e não cobre R4.H2 em geral.

**Limite.** Uma estrela toda sainte de ordem n≥4 tem d=1 e k=n−1 e escapa ao critério básico, mas satisfaz o da arborescência equivalente. Para uma estrela com três folhas de cada orientação e raiz central, D₀=U₀=3 e a=b=1, de modo que os dois déficits são 3. Ao passar para qualquer folha, na melhor orientação o déficit cai a zero, pois D₀=2, b=1 e a=2. A árvore escapa a ambos os testes embora seja tratável por outros métodos. Para R4.H2 resta investigar árvores com ambos os déficits não negativos em todas as raízes e sem caminho dirigido suficiente, em particular usando as informações de grau quatro.

## Alternativa local sob indução

Prova informal, condicional à indução de Sumner para ordens menores, para a família da [R24288](../R24288/Peripheral.md). Seja H≥5 o número de centros, com cinco folhas-sumidouro próprias por centro e nove internos em cada ligação. Então n=15H−9. A redução adicional da R24288 deixa em cada ligação terminal apenas duas orientações possíveis. Ou a ligação é dirigida do interior para a periferia, ou o primeiro interno é uma fonte e os dois segmentos saem dela. Chamaremos estas ligações de dirigidas e com fonte, respectivamente. Cada braço contém 15 vértices além do centro interior. Uma vassoura dirigida de 15 vértices cabe em 19 posições, pela ordem mediana da R24288. O mesmo argumento usa 18 posições para a vassoura de 14 vértices obtida apagando o primeiro interno.

### Centro periférico com pelo menos uma fonte

Se um centro z possui g≥0 braços terminais dirigidos, h≥1 braços terminais com fonte e uma única outra ligação, basta que H≥2(g+h+1). A outra ligação tem orientação arbitrária. O lema do arbusto usado abaixo permite, num conjunto de pelo menos 15g+18+h posições, tomar z de máximo grau de saída local e imergir os g braços dirigidos e as cinco folhas próprias de z, mesmo depois de reservar até h predecessores locais de z. Para g=0 basta a média para dar as cinco saídas.

A peça removida tem ordem M=6+15(g+h). A R24288, substituindo a peça por M−1 folhas fictícias no extremo da única aresta de ligação à parte preservada, dá um conjunto livre R de tamanho N=n+M−2 e candidatos S⊆R de tamanho M−1 para z. Temos N≥3M+7. Ponha D=M+3 e U={x∈R | d⁺_R(x)≥D}. Por média no complemento, |U|≥N−2D+1≥D−1.

Chame ruim o candidato que recebe menos de h arcos de U. Em U há no máximo 2h−1 ruins por média. Se algum ruim estiver fora de U, ele vence pelo menos |U|−h+1≥D−h>0 vértices em U. Logo |R∖U|<2D−1, pois a igualdade saturaria todos os graus de saída de R∖U com suas vitórias internas. Assim |U|≥D. Entre r≥1 ruins fora de U, algum vence pelo menos (r−1)/2 dos demais. Portanto

    D−1 ≥ D−h+1+(r−1)/2,

o que implica r≤2h−3. Em particular, para h=1 não há ruins fora de U. No total excluímos no máximo 4h−3 candidatos, restando ao menos 15g+11h+8≥15g+18+h.

Tome z de saída máxima nesse conjunto bom. Reserve h predecessores distintos de z em U para as fontes. Os que pertencem ao conjunto bom são predecessores locais, portanto a reserva é permitida pelo lema do arbusto. Coloque os g braços dirigidos e as cinco folhas de z. Para cada fonte, na sua vez de completar o braço, há no máximo M−14 posições usadas em R, incluindo a própria fonte que não vence a si mesma. Portanto restam ao menos D−(M−15)=18 saídas livres. Faça aí a imersão da vassoura restante de 14 vértices, o que completa o braço. Todas as incidências com a parte preservada são respeitadas pela escolha de z em S.

Em particular, enraizando num centroide de um esqueleto que não seja estrela, a conta vale em qualquer centro não raiz cujos filhos sejam todos terminais. Sua subárvore tem no máximo H/2 centros.

### Estrela mista

Seja z o centro da estrela, g≥1 o número de ligações dirigidas e h≥1 o de ligações com fonte. Temos n=15(g+h)+6. Se algum vértice tem pelo menos 15g+5 saídas e 15h+4 entradas, fixe z nele. Coloque os g braços dirigidos em suas saídas e depois as cinco folhas de z. Para o último braço há ao menos 20 posições. Nas entradas coloque os h braços com fonte, cada qual uma vassoura de 15 posições apontando também para z a partir do seu início. Ao último sobram pelo menos 19 posições.

Se essa janela está vazia, o torneio se divide em L de saída ≤15g+4 e B de entrada ≤15h+3. Por média |L|≤30g+9 e |B|≤30h+7. Como a ordem é 30(g+h)+10, segue |L|≥30g+3 e |B|≥30h+1. Tome z de saída máxima em L. Ele vence pelo menos 15g+1 posições de L e no máximo três de B. O lema do arbusto cabe em L pois 30g+3≥15g+18. Em B há pelo menos 30h−2≥15h+4 predecessores de z, suficientes para os braços com fonte.

A estrela só com fontes já estava na R24288. Na estrela só com ligações dirigidas, um vértice de grau máximo tem pelo menos n−1=15g+5 saídas e a primeira construção basta.

