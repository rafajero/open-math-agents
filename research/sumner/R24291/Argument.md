# R24291 · Ramificações em cadeia

**Lema auxiliar, prova informal.** Em uma arborescência de entrada A, tome centros distintos c₁,…,cₕ nessa ordem num caminho dirigido, a distâncias dᵢ≥2 entre cᵢ₋₁ e cᵢ. Em cada cᵢ acrescente braços dirigidos para cᵢ, de comprimentos arbitrários ≥5, disjuntos fora de cᵢ. Pode não haver braços em alguns centros. Pode haver uma cauda dirigida de comprimento arbitrário depois de cₕ. Se t é a ordem de A, bastam t+h−1 lugares de um torneio. Pode-se prescrever a raiz de A no último lugar de qualquer ordem mediana global desse torneio. Os comprimentos contam arestas.

Aqui as ramificações precisam estar num único caminho **dirigido**. O caso de duas ramificações da R24290 fica coberto com uma posição extra se todos os braços livres têm comprimento ≥5 e as duas ramificações estão a distância ≥2. O lema também serve dentro de uma componente de entrada da construção de [R24289](../R24289/Directed.md), sem impor qualquer imagem fora do bloco.

## Oferta numa ordem mediana

Ordene os vértices maximizando o número de arcos para a direita. Cada intervalo herda essa propriedade. Vértices consecutivos dão arco para a direita. Num intervalo terminado em z, sejam O as saídas e I as entradas de z, sem z. Em todo sufixo anterior a z, há pelo menos tantas entradas como saídas, por deslocamento de z ao início do sufixo.

Para todo T⊆O não vazio, algum y∈T satisfaz

    4 d⁺_I(y) ≥ |T|+3.

De fato desloque T para depois de z, sem inverter sua ordem. Para y∈T sejam i,o os números de posições posteriores em I,O e r o número de elementos posteriores em T. Temos i≥o+1. Passam de um lado ao outro de y exatamente i+o−r+1 vértices, incluindo z. No máximo o−r+d⁺_I(y) desses arcos eram para a direita. Logo o ganho de y é pelo menos r+2−2d⁺_I(y). A soma dos ganhos é não positiva e Σr=|T|(|T|−1)/2, provando a cota. Só usamos maximalidade global nessa conta e nas propriedades de intervalos.

## Aranha com uma ligação adicional

No intervalo terminado em z queremos braços de comprimentos l₁,…,lₖ≥5, com soma S. Há duas versões.

* Ordinária, com S+1 posições.
* Com x na primeira posição, x∈O. Além dos braços exigimos x→w→z, com w distinto de todas as imagens dos braços. O intervalo tem S+3 ou S+4 posições.

Na versão com x, retire x das posições disponíveis aos braços. Seja s a quantidade de posições disponíveis em O. Na versão ordinária s≤⌊S/2⌋. Na outra, s≤⌊(S+3)/2⌋−1=⌊(S+1)/2⌋. Portanto s≤Σ(lᵢ−1), inclusive se S=0. Preencha sucessivamente as capacidades lᵢ−1 com s unidades até esgotá-las. Descarte as capacidades não utilizadas. Percorra as quantidades positivas na ordem inversa. Apenas a primeira pode ser inferior a quatro.

Cada quantidade r pede um caminho de r posições de O seguido de uma posição em I. Se há j quantidades posteriores com soma p, então p≥4j. Há r+p posições disponíveis em O. Num caminho hamiltoniano desse subtorneio, as últimas p+1 posições são fins possíveis de um segmento de r posições consecutivas. Denote este conjunto de fins por T. Os arcos x→w e dos fins para I serão escolhidos **na volta** da recursão.

* Se não há x pendente, aplique a cota a T. Algum fim vence pelo menos (p+4)/4≥j+1 posições em I. Reserve o segmento correspondente, processe as j quantidades posteriores no restante e escolha uma saída livre em I para o fim reservado.
* Se x está pendente, aplique a cota a T∪{x}. Algum vértice vence pelo menos (p+5)/4>j+1 posições em I. Se for um fim em T, reserve seu segmento e processe as j quantidades restantes com x ainda pendente. Na volta, j+1 posições em I foram usadas, contando w. Se for x, processe todas as j+1 quantidades presentes sem x pendente e só então escolha w entre as saídas livres de x em I.

A recursão diminui o número de segmentos mais o indicador de x pendente. Sem segmentos, se x ainda estiver pendente, a cota para {x} dá w. Ao terminar, todas as posições disponíveis em O foram usadas. Restam em I posições suficientes para completar cada segmento ao comprimento do respectivo braço. A inserção de um vértice de I num caminho dirigido que termina em I mantém um caminho com último vértice em I. Basta inseri-lo no início se vence o primeiro, no fim se perde do último ou numa transição apropriada. Os braços ainda vazios usam caminhos hamiltonianos em I. Cada último vértice aponta para z.

## Recorrência dos blocos

Ignore inicialmente a cauda. Escreva Sᵢ para a soma dos comprimentos dos braços de cᵢ e defina

    b₁ = 1+S₁,      bᵢ = bᵢ₋₁+dᵢ+Sᵢ+1.

Para cada i e cada ε∈{0,1} para o qual haja posições suficientes, toda a parte até cᵢ cabe no prefixo de comprimento bᵢ+ε com cᵢ no último lugar. Para i=1 use as últimas S₁+1 posições do prefixo e a versão ordinária.

No passo i≥2 escreva b=bᵢ₋₁, d=dᵢ. Sejam z a posição bᵢ+ε e x a posição b+d−1.

* Se x→z, termine a parte anterior em b. Siga pelas posições consecutivas até x e daí para z. São d arestas. Use para a nova aranha as últimas Sᵢ+1 posições até z, todas posteriores a x.
* Se z→x, termine a parte anterior em b+1. Siga pelas posições consecutivas até x, percorrendo d−2 arestas. Para d=2 o próprio centro anterior ocupa x. O intervalo de x até z tem Sᵢ+3+ε posições. Aplique a versão com x para obter as duas arestas restantes e a nova aranha. Só x é compartilhado com o caminho já feito.

Assim o último centro ocupa bₕ na versão ε=0. Como bₕ é a ordem da parte construída mais h−1, basta prosseguir pela cauda usando as posições consecutivas restantes. Isto prova o lema.

## Uso no orçamento global

Para cada componente admitida escolha o menor custo disponível, em particular h−1 pelo lema ou o número de folhas de entrada menos um pelo Teorema 12 dual de [Dross e Havet](https://arxiv.org/pdf/1812.05167). Componentes que são caminhos custam zero. Com raiz fonte e E igual à soma dos custos, a condição 2E+1≤a da R24289 continua suficiente, onde a conta os vértices que apontam para pelo menos um filho. O argumento do bloco não exige semigrau mínimo.

O obstáculo à recorrência geral é um centro com duas subárvores já ramificadas chegando por ligações diferentes. A construção acima só garante uma posição x prescrita. Uma extensão útil seria uma regra para inserir a segunda subárvore preservando a ligação da primeira e controlando o consumo comum de I. O lema isolado não demonstra R4.H2.
