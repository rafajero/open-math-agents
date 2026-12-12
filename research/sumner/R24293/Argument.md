# R24293 · Reservar os filhos adjacentes na entrada

**Prova escrita auxiliar.** Estendo o lema de [R24292](../R24292/README.md) a ligações de comprimento um entre ramificações da arborescência de entrada. A extensão tem custo explícito, que pode ser zero mesmo com arbitrariamente muitas adjacências. Não resolve todas as misturas de comprimentos.

## Recorrência

Na arborescência de entrada, chame de ramificação um vértice que recebe de pelo menos dois filhos. Comece na ramificação superior, retirando a cauda até a raiz conforme o item 1 de [Argument.md da rodada anterior](../R24292/Argument.md). Se não há ramificação, Rédei basta. Em cada ramificação z separe os ramos ao descer até a próxima ramificação ou ponta. Denote por Mᵢ a ordem da subárvore a partir da ramificação filha i, incluindo essa filha, mais seu custo recursivo. Defina

- B como a soma dos Mᵢ das filhas à distância um.
- g como o número das demais ramificações filhas, a distâncias dᵢ≥2. Para elas use Lᵢ=Mᵢ+dᵢ−2 e K=ΣLᵢ. Tome ε=1 se alguma dᵢ=2 e ε=0 caso contrário.
- f como o número de braços até pontas, S a soma de seus comprimentos e m o número dos de comprimento um ou dois.

O custo local, que se soma aos das subárvores, é

    r = max(0, B − (K−g + S−2f + m + ε + 1)),
    custo local = m + ε + r.

A arborescência com raiz em z cabe em qualquer torneio de ordem igual à sua ordem mais o custo total. A imagem de z pode ser qualquer vértice de entrada máxima. Para a cauda superior retirada, o lema de cauda livre recompõe a árvore sem custo, agora sem prescrever a imagem da raiz.

## Prova

Use indução nas ramificações. Escreva I e O para as entradas e saídas da imagem de z. Há B+K+g+S+m+ε+r posições fora dela e |O|≤|I|. Cada Mᵢ é pelo menos cinco, pois cada um de ao menos dois ramos da ramificação custa ao menos duas posições, contando reservas. Para x em O, seu número D(x) de vitórias em I é ao menos 1+d⁻_O(x) por maximalidade. Na lista de O ordenada por D crescente, a posição j, numerada desde um, tem D≥1+⌊j/2⌋ pela média nas primeiras j posições.

Trate inicialmente apenas os g blocos a distância pelo menos dois. Como na R24292, tome o maior prefixo cuja soma de Lᵢ cabe em O, deixando s sobras com os menores D. Os blocos desse prefixo usam Lᵢ posições em O e uma em I. Uma cauda livre de dᵢ−2 arestas em O permite usar a indução na subárvore e depois escolher a última saída para I. Com j blocos anteriores, o fim da cauda em O tem D≥1+⌊(s+5j+1)/2⌋.

Se todos os g blocos couberam, ponha h=m+ε+r. Temos

    2s ≤ B+g+S+h−K ≤ 2(S−f+h)+1.

A segunda desigualdade é precisamente a definição de r. Logo u=max(0,s−h) cabe nas capacidades dos braços livres, de soma S−f. Se u>0, preencha sucessivamente as capacidades de comprimento menos um até somar u. Percorra as porções positivas na ordem inversa. Para uma porção de tamanho l com j porções posteriores de soma p, estas são cheias e p+h≥2j, pois h≥m. Restam l+p+h posições de O. Um caminho hamiltoniano nelas dá p+h+1 finais de segmentos de tamanho l. Algum desses finais vence pelo menos j+1 posições de I pela média acima. Reserve o segmento e, na volta da recursão, uma saída ainda disponível em I. O número q de porções positivas satisfaz q≤⌈s/2⌉, pois se q>0 temos 2(q−1)+1≤u+h=s. Os q finais escolhidos em I deixam uma saída livre a cada bloco em O, pois 1+⌊(s+5j+1)/2⌋>q+j. Complete os braços com posições de I, por inserção em caminhos ou Rédei. Até h posições de O podem sobrar. A conta inclui g=0.

Se algum dos g blocos não coube, vale sem alteração o caso misto da R24292. Após j reservas dos blocos em O, proteja a última saída de cada sobra. Há no máximo min(s,2j+1) sobras assim ameaçadas, e 1+⌊(s+5j+1)/2⌋>j+min(s,2j+1). Para o primeiro bloco que não coube, s<Lᵢ. Se s>0, use o item 2 da prova anterior com Mᵢ e cauda de dᵢ−1 arestas, as s sobras e as posições livres de I. Há pelo menos duas posições de I no bloco e, se dᵢ=2, a reserva ε cobre a eventual perda de uma posição de O. Se s=0, nenhum bloco misto é necessário. Complete os demais blocos e os braços livres em I.

Nos dois casos as posições não utilizadas em O são no máximo m+ε+r. Logo restam em I pelo menos B posições, contabilizando como utilizadas as reservas recursivas já atribuídas. Separe conjuntos disjuntos de tamanhos Mᵢ às filhas adjacentes. A indução as realiza ali e qualquer imagem de sua raiz aponta para z. Isto encerra a indução.

## Aplicação e alcance

Escolha uma fonte na árvore original. Calcule o custo total E de todas as componentes formadas pelos arcos do filho para o pai, conforme a recorrência. Se a conta os vértices com ao menos um filho ao qual enviam arco, basta 2E+1≤a pela [reconstrução da R24289](../R24289/Directed.md). Vale a partilha entre irmãos da [R24290](../R24290/README.md) antes dessa comparação. Não se usa hipótese indutiva de Sumner.

Na família com H centros, folhas-sumidouro próprias e ligações de uma ou pelo menos três arestas, denote por A o número das ligações de uma aresta. Se M dos braços terminais curtos começam em internos de ligações longas e b começam em centros, então a≥H+M e M≤H−1−A. De fato, esses internos apontam para seu filho e são distintos. Cada braço assim contado percorre parte de uma ligação longa a partir de seu extremo mais próximo da raiz, e dois braços não usam a mesma ligação longa. Se a raiz é interna à ligação, nenhum dos extremos a percorre em direção aos filhos. Não há braços começando em folhas próprias. Logo também basta

    2(b+Σε+Σr) ≤ A,

pois E=M+b+Σε+Σr. Essa condição mais simples pode perder a folga de orientações específicas.

**Exemplo de custo zero com adjacências inevitáveis.** Um centro v que é fonte envia caminhos dirigidos de comprimento três a t≥2 centros zᵢ. Para cada i, outro centro yᵢ aponta diretamente a zᵢ. Dois centros terminais enviam caminhos de comprimento três a yᵢ e mais cinco centros terminais enviam caminhos de comprimento quatro a zᵢ. Use centros e internos distintos em cada ramo e acrescente uma ou mais folhas-sumidouro a cada centro. Em yᵢ o tamanho pago é sete. Em zᵢ temos B=7, g=0, S=20, f=5, m=ε=0, portanto r=0. A fonte v dá E=0, logo Sumner vale nesta família. Nenhuma raiz torna todas as adjacências ascendentes, pois os lados das caudas de y₁→z₁ e y₂→z₂ são disjuntos. Mesmo escolhendo outra raiz, em pelo menos t−1 ramos resta yᵢ→zᵢ entre ramificações de entrada. Para a raiz v, H=1+9t e a=1+11t. O custo clássico de seis por componente daria 2E+1=12t+1>a, e os pais externos são distintos, cada um com um único filho.

**Limite do método.** A exigência de alojar cada filha adjacente inteiramente em I pode ser cara. Por exemplo, trocando os cinco braços de comprimento quatro de zᵢ por um único de comprimento três, B permanece sete e r sobe a cinco. O critério com raiz v falha. Isso não é obstrução à imersão, pois o custo usual pelo número de folhas da componente pode ser melhor. O próximo passo para essa estratégia é permitir que uma subárvore adjacente ocupe também posições de O, mantendo apenas a sua raiz em I.
