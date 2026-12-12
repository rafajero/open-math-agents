# Reserva de folhas durante a inserção de uma floresta

**Prova escrita.** Tome uma arborescência de saída C com c≥2 vértices e k pontas. Acrescente Q folhas-sumidouro aos vértices de C e uma floresta de entrada com P vértices externos orientada para C. Seja a o número de pais com filhos na floresta de entrada, incluindo as ligações em C. Seja δ≥0 inteiro com a≥k+δ. Separe em uma ordem mediana de um torneio de ordem 2n−2, n=c+P+Q, os tamanhos

    L=2P+c−k−1−δ,   M=c+k−1,   R=2Q+δ.

Os tamanhos somam 2n−2 e L é não negativo, pois a≤P. No bloco M, o [Teorema 12 de Dross e Havet](https://arxiv.org/pdf/1812.05167) imerge C com todos os filhos à direita dos pais. Exija para cada pai v de folhas-sumidouro que o número t de vértices da cópia de C estritamente depois de v satisfaça

    t ≤ 2e + δ,

onde e conta as folhas-sumidouro cujos pais estão estritamente depois de v. Então a imersão se estende.

## Prova

Reserve apenas posições posteriores ao respectivo pai para as folhas-sumidouro. Inicialmente há casamento. Para um conjunto não vazio de pedidos tome o último pai v na ordem. Há R+t+g posições posteriores, com g vagas centrais fora de C. Pelo menos metade é vencida por v, e descontar t posições do núcleo deixa pelo menos Q−e opções, tanto quanto o conjunto pede. Aplique Hall.

Agora percorra o bloco e a esquerda pelo guloso de entrada, da direita para a esquerda, invertendo as setas. Ao considerar uma vaga central, só a utilize se a exclusão mantiver Hall para todas as folhas-sumidouro. Uma vaga que não se pode excluir continua indispensável enquanto o sistema encolhe. No fim do processamento central, fixe como bloqueadas todas as b vagas centrais ainda livres indispensáveis. Se tivessem sido proibidas desde o início, as escolhas seriam idênticas, pois nenhum lugar efetivamente escolhido está entre elas e toda recusa por Hall permanece bloqueada. Posições à esquerda não são opção de folhas-sumidouro.

Sejam u as vagas centrais tomadas pela entrada. Provaremos b≤u. Para b>0 existe um conjunto apertado de pedidos cuja vizinhança contém todas as b vagas. De fato cada recusa dá uma família apertada, e a união de duas famílias apertadas é apertada por submodularidade e Hall. Ver common_tight em [Lock.lean](Lock.lean). Retome v,t,e,g para a família apertada, contando em g as vagas centrais iniciais posteriores a v. Dessas, v₁≤u foram consumidas pela entrada. Sejam z as posições da vizinhança até v inclusive e w as vitórias de v após v. Temos

    2w ≥ 2Q+δ+t+g,
    w+z+e ≤ Q+t+v₁,
    b+v₁ ≤ z+g.

A segunda desigualdade desconta no máximo t+v₁ vitórias e usa a igualdade de Hall. A terceira separa vagas indispensáveis antes e depois de v. Assim 2z+g≤2v₁, logo b≤v₁−z≤u. Estas contas estão em locks_paid.

Pela [contagem unilateral](Argument.md), se a entrada falhasse teríamos L+a+2+u≤2P+c+b. A definição de L, a≥k+δ e b≤u impedem isso. Conclua com o casamento preservado. O caso Q=0 usa b=0 diretamente.

## Condição verificável sem conhecer a ordem

Pode-se atribuir cada vértice não raiz de C a uma ponta descendente, contando a própria ponta. Se cada ponta recebe carga no máximo duas vezes o número de suas folhas-sumidouro, basta δ=0. Cada vértice posterior a v foi atribuído a uma ponta posterior. Até δ unidades de excesso total são admissíveis.

Nos cinco braços de comprimento d com sete folhas-sumidouro por ponta, basta d≤14 e um apêndice de entrada em cada ponta, de tamanho arbitrário. Para d=15 também basta. No guloso crescente a raiz coloca os cinco filhos nas nove posições seguintes ou antes, pela propriedade mediana. Toda ponta está pelo menos quinze posições adiante da raiz. Assim, para cada v com pedidos, as primeiras posições de todos os braços já passaram e cada ponta posterior responde por no máximo quatorze vértices posteriores a v. Não há hipótese de indução nesta prova escrita.
