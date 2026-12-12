# R24290 · Estrelas subdivididas e reservas compartilhadas

O alvo da Frente 1 é o caso de semigrau mínimo quatro de [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2). Ele continua aberto. A prova escrita abaixo dispensa as hipóteses do torneio além da ordem e da orientação completa. Não se reivindica prioridade bibliográfica.

**Família demonstrada.** Tome uma estrela com H≥2 centros, incluindo o centro comum c e os H−1 extremos. Substitua cada aresta por um caminho de pelo menos três arestas, com comprimentos e orientações arbitrários. Acrescente a cada centro um número positivo arbitrário de folhas-sumidouro. A árvore orientada assim obtida, de ordem n, cabe em qualquer torneio de ordem 2n−2. Vale o dual. Em particular, os 15 centros com seis folhas próprias e nove internos em cada ligação da [R24289](../R24289/Directed.md) deixam de ser uma obstrução, para qualquer número de centros. A topologia aqui é de estrela. A R24289 permitia qualquer topologia para cinco folhas e nove internos.

## Aranha de entrada

Uma aranha de entrada tem braços disjuntos de comprimentos positivos orientados para o vértice comum. O comprimento conta os vértices além do centro. Se t é a ordem total, L o comprimento máximo e m o número de braços de comprimento um ou dois, bastam t+e posições com

    e = max(m,L−2).

Escolha no torneio dessas posições um vértice z de grau máximo de entrada. Sejam O as saídas de z e I suas entradas. Para y em T⊆O, y vence em I pelo menos 1+d⁻_T(y) vértices. De fato o grau de entrada de y conta z, as derrotas em T e as derrotas em I, e não excede |I|.

Percorra primeiro os braços de comprimento l≥3. Enquanto houver pelo menos l−1 vértices ainda livres em O, tome os últimos l−1 de uma ordem mediana do restante T de O. Eles formam um caminho cujo último vértice y perde de pelo menos ⌊|T|/2⌋ vértices de T. Isso decorre das trocas de vizinhos consecutivos e do deslocamento do último para a primeira posição. Reserve esse caminho. Seu último passo para I será escolhido em ordem inversa. Se faltar espaço, sobram no máximo L−2 vértices em O. Nesse caso não se separam mais caminhos e todos os braços ainda não iniciados serão inteiramente colocados em I.

Se todos os braços longos foram iniciados, sejam u e v as quantidades de braços de comprimento um e dois, d a quantidade de longos, B a soma de seus comprimentos e p o número de posições ainda livres em O. Temos

    2(p+B−d) ≤ B+u+2v+e,    B≥3d,    u+v≤e.

A primeira desigualdade vem da escolha de z. Logo q=max(0,p−e) satisfaz q≤v e 3q≤p. Para q braços de comprimento dois use uma posição de O seguida de uma de I. Com j<q pares já feitos, escolha no restante de O um vértice com pelo menos ⌊(p−j)/2⌋ derrotas locais. Ele vence mais de j posições em I, logo alguma livre. Restam no máximo e posições em O.

Agora complete os caminhos longos reservados, do último para o primeiro. Quando um caminho foi reservado em T com r=l−1≥2 posições, no máximo (|T|−r)/2 posições de I foram gastas nas escolhas posteriores já concluídas. A indução começa com zero ou q≤p/3. O último vértice do caminho vence pelo menos 1+⌊|T|/2⌋ posições em I. Escolha uma livre e o gasto passa a ser no máximo |T|/2. Cada posição de I aponta para z. Como ficam no máximo e posições sem uso em O, há espaço em I para os demais braços, usando caminhos hamiltonianos em subconjuntos disjuntos de tamanho prescrito. Isto prova o lema.

## Aplicação à árvore

Usamos a construção do [Teorema 12 e do Lema 15 de Dross e Havet](https://arxiv.org/pdf/1812.05167), detalhada na R24289. Para uma raiz fonte, cada componente não trivial dos arcos em direção à raiz é uma arborescência de entrada C de ordem t. Seu topo tem pai f externo que aponta para ele. Se C cabe em qualquer torneio com t+e posições, substitua seus arcos por arcos de f para todos os seus vértices, preservando o arco existente, e acrescente e novos filhos de f. O guloso do Teorema 12 admite escolher a ordem dos filhos depois de ver as posições. Assim C pode ser imersa nas suas posições e os filhos fictícios recebem as sobras. Uma falha em reservar todos os filhos permitiria continuar arbitrariamente numa ordem de filhos para a qual o teorema falharia. No fim remova os fictícios. Se E é a soma das reservas extras e a conta os vértices que apontam para algum filho antes da substituição, a arborescência auxiliar tem n+E vértices e n+E−a folhas de saída. Basta 2E+1≤a.

Se não houver arco de ligação chegando a c, escolha c como raiz. As componentes de entrada são caminhos, com E=0. Caso contrário tome o maior segmento dirigido que termina em c ao longo de uma ligação. Seja L seu comprimento. Seu início é fonte, pois é um centro periférico ou o arco anterior aponta para longe do segmento. Use esse início como raiz. A única componente de entrada que pode ramificar é a de c, formada pelos segmentos dirigidos que chegam a c pelas outras ligações. Cada braço tem comprimento no máximo L. Se não houver braço, E=0. Nos demais casos a cota ordinária do Teorema 12 dual é o número de braços menos um. Com o novo lema, obtemos

    E ≤ min(max(0,H−3), max(m,L−2)).

Cada um dos m braços curtos começa num interno que aponta também para longe de c, pois a ligação inteira tem pelo menos três arestas. Esse interno aponta para um filho. Contando também os H centros e os L−1 internos do segmento que contém a raiz, todos distintos, temos a≥H+L−1+m. Como m≤H−2, temos 2m+1≤a. Se E>m, então E≤H−3 e E≤L−2, logo 2E+1≤H+L−4≤a. A aplicação está provada.

## Economia local para outras topologias

Quando várias componentes compartilham f, inclua os filhos comuns como blocos de tamanho um e custo extra zero. Para blocos de tamanhos tᵢ e custos eᵢ em uma ordem fixa, basta reservar além da soma dos tamanhos apenas

    maxᵢ max(0, eᵢ − Σ tⱼ), com a soma sobre j>i.

Ao colocar um bloco, apenas tᵢ posições são consumidas. Basta descontar da exigência de cada bloco o tamanho dos blocos posteriores. Ordenar por eᵢ decrescente minimiza a reserva por troca adjacente. Se o primeiro custo é positivo e há outro bloco, poupa-se ao menos uma posição em relação à soma dos custos. Isto resolve Δ=0 ou 1 nessas condições, pois cada posição poupada reduz o déficit em dois. [Argument.md](Argument.md) apresenta uma via independente por paridade.

## Auditoria e limites

* SharedSlots.lean demonstra o empacotamento abstrato e a economia estrita. StarBudget.lean demonstra as contas do lema e da aplicação. SpiderTen.lean formaliza o estágio misto dual de braços de dez vértices, com até cinco sobras, sob hipótese de oferta de entradas da R24289. TightWindows.lean formaliza as igualdades de contagem nas janelas. A reconstrução em árvores e o teorema da família continuam em prova escrita.
* check.py repete os 51.344 perfis estruturais anteriores com multiplicidade. Só a reserva compartilhada recupera 164 dos 609 perfis que escapavam. Restam 445 antes do lema da aranha. Estes números não medem o residual de R4.H2.
* spider.py verifica diretamente disjunção e arcos de aranhas em torneios. Os testes exaustivos são por vetor de comprimentos e torneio rotulado. A semente dos testes adicionais é 24290.
* Próximo passo prioritário é tratar componentes com duas ramificações em níveis diferentes. A seleção de grau máximo foi feita em um único centro. Para repetir a construção dentro de um braço ramificado, a imagem do segundo centro precisa também se ligar ao primeiro.
