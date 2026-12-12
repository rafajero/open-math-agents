# R24292 · Ligações de orientação arbitrária

A Frente 1 de [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2) permanece aberta. Os resultados são provas escritas com partes formalizadas. Não se reivindica prioridade bibliográfica.

## Resultado para Sumner

Tome uma árvore qualquer com H≥2 vértices, chamados centros. Substitua cada aresta por um caminho de pelo menos três arestas, de comprimento escolhido separadamente. Oriente **cada aresta de cada caminho livremente**. Acrescente a cada centro uma ou mais folhas que recebem arco dele. A árvore final de ordem n cabe em todo torneio de ordem 2n−2. Vale a reversão global. Não há limite de profundidade ou de grau do esqueleto, nem uso de hipótese indutiva ou do semigrau quatro.

O resultado reúne a liberdade de topologia da [R24291](../R24291/README.md) e de orientação da [R24290](../R24290/README.md). As hipóteses sobre as folhas e a subdivisão importam. Para núcleos orientados para uma raiz, [Argument.md](Argument.md) permite ainda ligações de duas arestas, com custo adicional, e sob suas hipóteses bastam dois pais de folhas quando todas as ligações têm comprimento pelo menos três.

## Extensão do lema a braços curtos

Na prova de Argument.md os centros da arborescência de entrada são os vértices de ramificação. Permita braços livres de qualquer comprimento positivo. Acrescente ao custo e uma posição por braço livre de comprimento um ou dois. A raiz continua podendo ser qualquer vértice de entrada máxima. Seguem as modificações completas ao passo indutivo.

No centro atual há g centros filhos, S vértices nos braços livres e m braços curtos dentre os f braços livres. Escreva K=ΣLᵢ como no argumento. Cada bloco tem Lᵢ≥5, pois um centro terminal e dois braços, incluindo suas reservas, custam pelo menos 1+2+2. Além de z há K+g+S+m+ε posições. A cada braço de comprimento l atribua capacidade l−1. Temos 2f≤S+m.

**Sem filhos ramificados ou todos os blocos em O.** Seja s=|O|−K. Pela maximalidade da entrada de z temos 2s≤S+m+g+ε−K≤S+m. Use u=max(0,s−m) posições de O nos braços livres. Cabe, pois u≤S−f. Preencha capacidades de modo sucessivo e processe as porções positivas em ordem inversa como em Argument.md. Se u>0, mantenha as m posições que podem sobrar disponíveis para escolha até o fim, sem fixar previamente quais serão. Com j porções posteriores de soma p, vale p+m≥2j, pois todas elas são cheias e cada uma tem pelo menos dois lugares salvo as de comprimento de braço dois. Para a porção atual de tamanho r, há r+p+m posições disponíveis. Um caminho hamiltoniano fornece p+m+1 fins possíveis, logo um deles vence pelo menos j+1 elementos de I. Reserve a saída na volta. O número q de porções é no máximo ⌈s/2⌉, pois se q>0 então 2(q−1)+1≤u+m=s.

Com j blocos anteriores, o último vértice da cauda de um bloco em O tem pelo menos 1+⌊(s+5j+1)/2⌋ saídas em I. Isto excede q+j. Reserve as saídas dos blocos após as das porções. Complete os braços em I. No máximo m posições de O deixaram de ser usadas. A conta inclui g=0.

**Quando algum bloco não cabe em O.** Os blocos inteiros de O ainda podem proteger a última saída de cada uma das s sobras. Após j reservas há no máximo min(s,2j+1) sobras ameaçadas. Vale

    1+⌊(s+5j+1)/2⌋ > j+min(s,2j+1).

Para s≤2j+1 use o limite s, para s≥2j+1 use 2j+1. A cauda mista do item 2 de Argument.md aplica-se sem mudança. O caso de ligação de duas arestas pode gastar a posição ε. Coloque os demais blocos e braços em I. Assim o custo total é o número de braços curtos mais o número de centros com algum filho ramificado à distância dois.

## Reconstrução na orientação original

Escolha como raiz uma fonte da árvore orientada. Para cada vértice, considere os filhos na árvore subjacente enraizada. Sejam a o número de vértices que apontam para algum filho e C as componentes não triviais formadas pelos arcos que apontam do filho para o pai. Cada C é uma arborescência de entrada. Sua raiz local tem pai externo que aponta para ela, pois a raiz global é fonte. Todos os H centros apontam para folhas próprias e por isso contribuem para a.

As ramificações de C só ocorrem em centros e quaisquer duas estão a distância pelo menos três. Se C for um caminho, use Rédei com custo zero. Caso contrário, retire provisoriamente o trecho sem ramificação entre a última ramificação e a raiz local. Aplique o lema de cauda livre do item 1 de Argument.md para reservar esse trecho e escolher a raiz do restante com entrada máxima local. O lema estendido realiza o restante. O custo de C é, portanto, no máximo seu número de braços terminais de comprimento um ou dois.

Seja M o total desses braços curtos. Cada um começa, no sentido dos arcos, em um interno de uma ligação. Não pode começar em uma folha própria, que é sumidouro, nem em outro centro, que estaria a distância pelo menos três. Esse interno tem um filho e aponta para ele, pois não recebe arco de filho em C. Esses M internos são distintos e dão a≥H+M. Cada braço usa a primeira aresta de uma ligação vista a partir do centro de ramificação para um filho. Uma ligação só pode ser usada assim a partir de um extremo, pois o outro extremo tem o caminho para a raiz passando pela ligação. Se a raiz é interna à ligação, nenhum extremo a usa assim. Portanto M≤H−1.

Pela [construção da R24289](../R24289/Directed.md), baseada no [Teorema 12 e no Lema 15 de Dross e Havet](https://arxiv.org/pdf/1812.05167), transforme cada C em filhos de seu pai externo, acrescentando as posições de reserva. O guloso permite escolher a atribuição dos filhos após ver o conjunto de imagens. Faça a imersão de C ali, deixando as posições excedentes para os fictícios. O conjunto de pais com filhos de saída permanece o mesmo. A arborescência auxiliar tem n+M vértices e n+M−a folhas de saída. Como 2M+1≤H+M≤a, o torneio exigido tem ordem no máximo

    (n+M)+(n+M−a)−1 ≤ 2n−2.

Remover os fictícios e restaurar os arcos internos a cada C dá a imersão. Esta prova também fornece um teste mais amplo para qualquer orientação em que as ramificações em cada C estejam a distância pelo menos dois. Some em E os custos do lema estendido. Basta 2E+1≤a para uma raiz fonte, admitindo a reversão global. A contagem automática acima não vale para folhas-fonte arbitrárias ou ligações muito curtas.

## Verificação e limites

* FreeTail.lean formaliza a seleção da sub-região com raiz de entrada máxima e caminho no complemento, incluindo todas as posições e a injetividade. TurnBudget.lean verifica as desigualdades de reserva, troca de máximo e contagem da orientação. A decomposição de árvores, a cauda com restrição do ponto final e a reconstrução permanecem em prova escrita. Logs com Lean 4.33.1 junto às fontes.
* check.py valida 900 núcleos com uma folga por centro não terminal. strong.py testa a versão refinada em 2.000 núcleos, incluindo 80 trocas externas e duas mudanças de máximo. Os testes são determinísticos por semente, com multiplicidade.
* full.py importa strong.py e verifica 240 imersões completas da família principal, incluindo todas as folhas. Confere cada arco original, injetividade e semigrau mínimo do torneio. A ordem usada satisfaz as desigualdades de avanço por intervalos necessárias ao guloso. Os torneios tinham semigrau mínimo quatro e até 206 vértices. Não se testaram as demais hipóteses de H2, dispensadas nesta família.
* Próxima prioridade para a Frente 1 é tratar diretamente ligações entre ramificações adjacentes. O bloco teria de terminar na própria raiz de entrada máxima, sem posição interna que permita mudar a orientação. Também falta absorver custos quando há muitas folhas-fonte e folhas-sumidouro simultaneamente.
