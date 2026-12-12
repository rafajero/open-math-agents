# R24294 · Estrela com ligações de uma e três arestas

**Prova escrita de um caso auxiliar.** Considere a estrela de centros com centro comum z. Há d ligações diretas orientadas para z e e orientadas para fora. Há também p ligações de três arestas cujo arco incidente em z chega a z, e q ligações de três arestas cujo arco incidente em z sai de z. As demais orientações são arbitrárias. Acrescente a cada centro um número positivo arbitrário de folhas-sumidouro. Se

    d ≥ p+1,      d+p ≥ 2q,

a árvore de ordem n cabe em qualquer torneio de ordem 2n−2. Como o teste a seguir só usa as orientações do núcleo, podemos também trocar simultaneamente d com e e p com q antes de testar. Não são necessárias a indução de Sumner ou hipóteses de conexidade.

## Redução e ideia

Apague as folhas próprias, deixando c=1+d+e+3p+3q vértices e h=1+d+e+p+q pais distintos. Pelo [lema de prefixo da R24293](../R24293/Adjacent.lean), basta imergir este núcleo em qualquer torneio de ordem

    N = c+h−1 = 1+2d+2e+4p+4q.

A reversão opcional aplica-se só a essa imersão, revertendo também o torneio do prefixo. O empacotamento da [R24284](../R24284/README.md) usava braços inteiros nas entradas e saídas. Aqui permitimos atravessar a divisão. Precisaremos apenas de caminhos dirigidos em qualquer torneio, por Rédei, e de caminhos com orientação arbitrária de três vértices em quaisquer quatro posições. Para estes, escolha um vértice com duas saídas ou duas entradas conforme a orientação desejada no meio.

Ponha T=e+3q. Chame baixa a posição com grau de saída global no máximo T.

## Muitas posições baixas

Escolha B com exatamente 2e+4q+1 posições baixas, se possível. Tome a imagem de z de máximo grau de saída em B. Sejam O e I suas saídas e entradas em B, b=|O|≥e+2q e s=|I|=2e+4q−b.

Comece pelas e+q ligações de saída. De cada uma tome o maior prefixo dirigido a partir de z. A soma S dos comprimentos satisfaz S≤T e S≤e+2q+D, onde D conta os prefixos de comprimento três. Para

    u = ⌈max(0,S−b)/2⌉

temos u≤D e 2u≤s. De fato S−b≤s−e−q, com e+q positivo se u>0. Reserve u caminhos z→x→y→w com x em O e y,w em I.

Para isso, cada y em I recebe em O pelo menos 1+d⁺_I(y) arcos, por comparação de seu grau de saída em B com b. Após j<u pares (y,w), no máximo um dos s−2j candidatos a y não vence outro candidato. Entre os demais, por média, algum vence pelo menos ⌊(s−2j−1)/2⌋ deles, portanto tem ao menos u−j predecessores em O. Escolha-o com algum w ainda livre. Na ordem inversa dos pares escolha os x distintos entre esses predecessores. Os prefixos restantes cabem em O por Rédei, pois o total gasto em O é S−2u≤b.

Após um prefixo incompleto o próximo arco chega ao fim do prefixo. Este está em B e tem pelo menos N−1−T predecessores globais. Até terminar as ligações de saída há no máximo T+1 posições ocupadas, incluindo o próprio fim, que não está entre seus predecessores. Assim há pelo menos N−1−2T=2d+4p−2q≥2 predecessores livres. Tome um ou dois deles, ordenando o par segundo o último arco exigido. As ligações de saída estão completas.

Como a imagem de z também está em B, restam ao menos 2d+4p−2q≥d+3p entradas globais livres. Coloque primeiro os p braços de três vértices, sempre com pelo menos quatro posições disponíveis porque d≥1, e em seguida os d diretos.

## Poucas posições baixas

Seja H o complemento das posições baixas, com pelo menos 2d+4p+1 vértices. Tome a imagem de z de grau de entrada máximo **em H**. Agora I,O são suas entradas e saídas em H. Escreva i=|I|≥d+2p e o=|O|. Se o grau de entrada global é pelo menos d+3p, ponha cada braço inteiro no seu lado. Nas saídas globais há pelo menos T+1 posições, inclusive uma de folga para o último caminho.

Caso contrário, designe por r>0 a falta para d+3p entradas globais. Temos

    r≤p,     i≤d+3p−r,     o≥d+p+r.

Escolha u=⌈r/2⌉ dos p braços de entrada. Cada um usará x em I e y,w em O, na ordem z,x,y,w da ligação. Após j<u desses braços, há i−j posições livres de I e o−2j de O. Temos 2j≤r−1.

* Se y→x, cada y em O vence em I pelo menos 1+d⁻_O(y) posições, por maximalidade local de z. Dos candidatos livres a y, no máximo um não permite escolher w livre em O no sentido exigido. Entre os demais, de quantidade pelo menos o−2j−1≥d+p, algum tem pelo menos j derrotas internas, por média. Escolha esse y, um w permitido e uma saída de y em I ainda livre.
* Se x→y, cada x em I vence em O pelo menos o−i+d⁻_I(x) posições, pela mesma maximalidade. Tome um x com pelo menos ⌊(i−j)/2⌋ derrotas entre as entradas livres. O número de suas saídas ainda disponíveis em O é pelo menos

      o−i+⌊(i−j)/2⌋−2j ≥ ⌊(d−p+3r−5j)/2⌋ ≥ 2.

  A última desigualdade usa d≥p+1 e r≥2j+1. Escolha duas dessas saídas e ordene-as conforme o último arco.

O gasto em entradas foi u. Há ainda d+3p−r−u≥d+3(p−u) entradas globais para os demais braços de entrada. Nas saídas globais restam

    N−1−(d+3p−r)−2u ≥ d+2e+p+4q−1 ≥ T+1,

pois p≥1 e d≥p+1. Complete os braços inteiros em cada lado como antes. Isso prova a imersão do núcleo, e o lema de prefixo repõe todas as folhas.

## Cobertura

[star.py](star.py) confere os parâmetros nos 380 perfis residuais de [R24293](../R24293/README.md). Todos satisfazem as duas desigualdades na orientação original. [Resultados](star.jsonl). Essa verificação estrutural identifica onde se aplica a prova, sem enumerar torneios ou multiplicidades. A demonstração simbólica permite qualquer quantidade positiva de folhas próprias em cada centro. O teste isolado deixa de fora, por exemplo, d=2, e=0, p=3, q=1. A extensão a ligações mais longas exige controlar as posições em que se pode iniciar um caminho de orientação prescrita. Topologias com vários centros de ramificação continuam fora deste argumento.
