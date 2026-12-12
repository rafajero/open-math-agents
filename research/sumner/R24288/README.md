# Sumner R24288 · Pais distintos e ramificações periféricas

O ramo geral com pivô de grau quatro permanece aberto. As implicações de imersão abaixo usam a indução de Sumner nas ordens menores. A família de ligações longas da rodada anterior já está coberta. A prova escrita usa hipóteses mais fracas sobre o torneio.

## Resultados compilados

1. [ParentWindow](ParentWindow.lean). Adie folhas-sumidouro de p pais distintos. Se o núcleo tem uma cópia com esses pais em grau de saída pelo menos d e 2n < 2d+p+3, ela se estende. De fato, se w folhas bloqueiam Hall, j−w omissões retiram no máximo j−w pais. O corte em R24266 dá 2d+p−(j−w)+3 ≤ 2(n−j+w), contradição. Basta ter 2(n−j)−2 vértices de grau ≥d e ao menos um. O terceiro lema combina isso com um centro de orçamentos i,k para os braços de entrada e saída, i+d≤2n−2 e 1≤k≤j. Se nenhum grau entre k e d−1 ocorre, no máximo 2k−1 vértices ficam abaixo de d. A coleção de folhas pode ter pais com outras saídas.
2. [SelectiveRoom](SelectiveRoom.lean). Se a união das saídas externas dos pais deficientes tem menos de w elementos, há pelo menos n+j−1−w predecessores comuns fora do núcleo. Para floresta residual de n−L vértices basta que cada peça tenha ordem ≤ j+L−w+1, com acréscimo da massa das peças estritamente menores na versão ordenada. Inclui alocação injetiva de folhas e colagem sob a condição de fronteira declarada. Não garante a existência dos blocos para toda árvore.
3. [ReservoirFork](ReservoirFork.lean). Em R com candidatos S⊆R, é possível escolher z em S com k saídas em R e h predecessores de grau ≥d em R se h,d≥1, k≤d, |S|≥2k+2h e 2|R|+|S|+4≥6d+4h. Se menos de 2h candidatos são altos, use a média entre os baixos para contar simultaneamente saídas internas e entradas a partir dos altos.

## Aplicação escrita em ordem geral

Fixe H≥3 centros organizados em qualquer árvore, cinco folhas-sumidouro por centro e r≥5 vértices internos por ligação. A ordem é n=(r+6)H−r. Exija em cada ligação terminal uma fonte interna apontando por caminhos dirigidos para os dois extremos. Nas demais ligações a orientação é arbitrária. A imersão vale sob indução, sem impor grau quatro. Para r=9 isso cobre a família que violava as duas cotas de densidade da sequência anterior. Para r>9 a restrição oficial n+4≤15H pode deixar de valer.

Use a [prova periférica](Peripheral.md) com o lema fork_reservoir acima. O conjunto S das M−1 imagens fictícias está em R de ordem n+M−2. Cada B de ordem b formado por caminho até um leque de cinco folhas cabe em b+4 posições por ordem mediana. Há três casos.

- Se a fonte de alguma ligação terminal não é vizinha do centro interior, escolha z um passo depois da fonte em direção ao interior. Use k=0, h=1, b≤r+4, M=b+2, d=b+5. A desigualdade equivale a 2n≥3b+29, pois |S|=b+1. De fato 2n≥4r+36≥3r+41.
- Caso contrário, fora de uma estrela, enraíze num centroide e tome o pai de maior profundidade com h filhos. Então H≥2h+2. Use k=5, b=r+5, M=6+(r+6)h, d=M+3. Temos M−1≥10+2h. A diferença 2|R|+|S|+4−6d−4h é pelo menos (r+2)h+2r−13≥0. A ligação ao restante é preservada pela folha fictícia, em qualquer sentido.
- Na estrela, com as fontes junto ao centro, o último braço encontra n−2−(r+6)(H−2)=r+10 posições, exatamente as necessárias pela ordem mediana. Se não há grau na janela [5,n−1], aplica-se a alternativa de grau alto de Peripheral.md.

A montagem completa permanece informal. A família de nove internos também admite o corte de R24283 quando a fonte não é adjacente ao centro interior. Não se trata de uma demonstração de H2. Em particular, se todos os caminhos terminais são dirigidos do centro interior ao periférico, não há fonte interna para a extração acima. Uma árvore formada por um caminho de centros com essas ligações terminais ainda pode atingir n+4≤3j. Próximo passo é impor uma raiz de caminho dirigido no conjunto de candidatos sem exigir um predecessor alto.

## Auditoria e continuidade

Lean 4.33.1 e Mathlib v4.33.1. Onze lemas desta rodada e seis pendentes de R24285–287 compilados. As declarações auditadas usam apenas propext, Classical.choice e Quot.sound ou um subconjunto. O arquivo HallBudget da sequência anterior formaliza estimativas e não a prova completa de Hall. O script check.py confere as condições numéricas, sem enumerar torneios.

Consultados os dois briefs públicos de Sumner e R4.H2, a redução R4, Hall finito e lemas de Finset da Mathlib, R24229, R24266, R24272–73 e R24281–87. A comparação de alcance é interna ao projeto, sem reivindicação de prioridade bibliográfica.
