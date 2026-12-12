# Sumner R24302 · Núcleo fixo com componentes mistas dos dois lados

**Alvo.** Excluir o semigrau quatro nas duas orientações sob as hipóteses oficiais e a indução de R4.H2. A rodada prova dois critérios de imersão válidos em torneios de ordem 2n−2, aplica-os a uma família mista ilimitada e conserva o alvo geral em aberto.

## Critério com expansão dos dois lados

Seja C uma subárvore conexa de ordem c≥1 de uma árvore orientada T. Cada componente de T−C tem uma única ligação a C. Oriente o parentesco pela distância a C. Classifique a componente no lado de saída se a ligação sai de C, e no de entrada se entra em C. Seja P o total de vértices do lado de entrada e Q o do lado de saída.

No lado de saída, conte em a₊ os pais de arcos que se afastam de C, incluindo os pais em C. Cada componente conexa de arcos que apontam para C dentro desse lado é uma arborescência de entrada. Inclua componentes unitárias na partição. Some em E₊ o número de folhas de entrada de cada peça menos um. No lado de entrada inverta todos os arcos e faça a mesma contagem, obtendo a₋ e E₋. Nesse caso os arcos que se afastam na orientação invertida são os arcos que apontam para C na original.

Suponha que C possa ser imersa em qualquer torneio de M posições, com M≥c. Então T é (2n−2)-inevitável se

    M + 2(E₋ + E₊) + 1 ≤ a₋ + a₊.

Também basta M + 2(E₋+E₊) ≤ a₋+a₊ quando M−c é par. Se a cópia central garante g₊ imagens de C antes do primeiro pai de saída e g₋ depois do último pai de entrada, pode-se somar g₊+g₋ ao lado direito. No caso par usa-se a versão com folgas posicionais da R24299.

### Prova

Para cada peça entrante do lado de saída de tamanho t e com l folhas de entrada, seja z sua raiz e f o pai de z mais próximo de C. Temos f→z. Troque a peça por t+l−1 filhos imediatos de f, dos quais l−1 são fictícios. Só se alteram os arcos internos da peça e a ligação f→z é mantida na árvore auxiliar. Qualquer filho sainte original de um vértice da peça segue ligado àquele mesmo vértice; isso preserva o conjunto de pais de saída, pois todo f que ganha filhos já possuía f→z. Execute a construção simétrica para as peças contrariando a direção do lado de entrada. Agora os lados têm P+E₋ e Q+E₊ vértices, com os mesmos a₋ e a₊ pais respectivos.

Aplique a intercalação de R24299 no bloco central com a cópia de C. A largura mínima à esquerda é 2(P+E₋)+c−a₋−1 e à direita é 2(Q+E₊)+c−a₊−1. As condições do enunciado fornecem uma vaga extra, ou a paridade da lacuna central. Se a posição dos pais fornece os ganhos g₊ e g₋, use os mínimos daquela rodada reduzidos pelas respectivas quantidades.

Quando um pai termina de reservar os filhos, separe as posições da peça em grupos de tamanho t+l−1. No subtorneio de cada grupo, o dual do [Teorema 12 de Dross e Havet](https://arxiv.org/pdf/1812.05167) imerge a respectiva arborescência de entrada. O arco com f é válido pois f venceu o grupo inteiro. Rotule as posições com essa cópia antes de processar, naquele lado, qualquer filho do pai. Se o turno pausa ao meio de uma lista, guarde as posições já tomadas e termine de reservar no próximo turno. Nenhum filho será processado entre essas duas etapas no mesmo histórico. O outro lado observa somente as posições tomadas. Uma falha em completar o grupo ainda constitui falha de um guloso unilateral: atribua arbitrariamente os lugares já selecionados a filhos distintos do grupo, complete as ordens locais e use a desigualdade de janelas. Essa justificativa vale também nas simulações de concessão de uma vaga da prova par. Ao completar os dois lados, apague os fictícios e restaure os arcos internos das peças.

## Alternativa com Hall do lado de entrada

Para cada componente cuja ligação entra em C, de ordem t, escolha um inteiro b≥t suficiente para imergi-la em qualquer torneio de ordem b. Não se exige que seja uma arborescência. Seja E_H a soma de b−t e r a quantidade de pais de ligação em C desse lado. No outro lado mantenha a expansão descrita acima. Basta

    M + 1 + 2(E_H + E₊) ≤ a₊ + r.

Quando a componente é uma arborescência de entrada, b=t+l−1 pelo Teorema 12 dual. Sob a indução da Frente 1, qualquer componente de ordem t≥2 admite b=2t−2, e a unitária b=1. Um núcleo arbitrário próprio admite M=2c−2 para c≥2 pela mesma indução. Se C é uma arborescência de saída com k pontas, podemos usar M=c+k−1 incondicionalmente.

**Prova.** Cada componente com capacidade b vira b pedidos de predecessores distintos no seu pai em C. Ao fim, cada grupo de b basta para a cópia, pois todos os vértices do grupo vencem o pai. Na lista mediana use L=2(P+E_H)+c−r posições à esquerda, M no meio e o restante à direita. Para um pai x dos pedidos, sejam t as posições do núcleo antes dele e e os pedidos de pais estritamente anteriores. Das t posições, no máximo c−r não têm pedidos, e cada outro pai anterior contribui ao menos um para e. Logo t≤c−r+e≤c−r+2e. Pelo dual da Reserva de R24299 há casamento inicial e, durante o guloso de saída, o número b₀ de vagas centrais indispensáveis ao casamento é no máximo o número u já gasto no centro por esse guloso. Congelar b₀ como bloqueadas desde o início reproduz seu histórico. O intervalo direito tem ao menos 2(Q+E₊)+c−a₊−1 posições e a falha exigiria no máximo 2(Q+E₊)+c−a₊−2+b₀−u. Assim o guloso termina. Reponha a floresta de entrada pelo casamento preservado e as peças contrárias como na primeira construção. O lema formal de colagem trata as componentes com blocos disjuntos e ligação uniforme.

## Aplicação direta ao centroide da Frente 1

Use a estrutura da R24298 após excluir o sumidouro interno e os cortes curtos: J é a árvore mínima das folhas-sumidouro, o é seu centroide ponderado, I₀ é a arborescência de entrada em J para o. Tome C=I₀ quando ela é não trivial, de ordem i e k pontas. Fora de C, os ramos de J são de saída e os anexos externos a J apontam para J. Escreva s para o número de internos de J fora de C, d para o número de pais do lado de entrada, incluindo os pais em C e os internos dos anexos de entrada. Assim a₋=d e a₊=s+k+1, pois todos os internos externos apontam para um filho em J, e cada ponta de I₀ e o próprio o também têm continuação de saída. Temos E₋=0. O custo E₊ é a soma dos excessos de folhas-fonte nos anexos aos vértices de J fora de I₀, conforme a decomposição da R24298.

O Teorema 12 dual dá M=i+k−1. Logo basta

    i + 2E₊ ≤ s + 1 + d,

ou i+2E₊≤s+2+d quando k é ímpar, pela paridade. Em particular, a concentração de folhas-fonte anexas a I₀ não entra no termo E₊ e não aumenta o lado esquerdo. Antes, colocar I₀ e todos esses anexos como uma única arborescência no prefixo podia aumentar o número de pontas exigidas sem limite. Esta exclusão condicional vale em qualquer ordem e a reversão cobre o pivô de entrada quatro. O residual em que a desigualdade falha continua aberto.

## Uma família irredutível ao teste de todas as raízes de R24298

Tome C = x₀→x₁←x₂→x₃←x₄. Em cada um dos cinco vértices comece um caminho de saída de comprimento d≥1. Em cada ponta acrescente duas folhas-fonte e h folhas-sumidouro. Acrescente ainda h folhas-fonte diretamente a cada um de x₀,x₄ e uma cerejeira entrante em cada um desses dois vértices. Cada cerejeira tem um pai fora de C com duas folhas-fonte. Tome h≥3d+10.

São n=21+5d+7h vértices e 14+7h folhas. Os cinco terminais dos caminhos têm simultaneamente entrada e saída pelo menos dois. Como teriam de pertencer ao coração, a exclusão do coração de quatro é satisfeita. A cota n+4≤3 vezes o número de folhas também vale. Temos a₋=4, a₊=5(d+1), E₋=0 e E₊=5. Para d≥2, basta M≤8 e uma vaga extra. Para d=1, use M=7, g₋=3, g₊=0 e M−c=2 par. Assim, **todos os d≥1 e h≥3d+10 são cobertos sem indução**, a partir da verificação do núcleo de sete posições abaixo.

O teste de todas as raízes da R24298 falha nos dois sentidos. Na direção original não existe vértice alcançável simultaneamente a partir de x₀ e de x₄. Pelo menos um deles fica fora da arborescência de entrada da raiz escolhida. O grupo de h folhas-fonte desse vértice fornece pelo menos h−1 filhos entrantes, ainda que se desconte uma ligação voltada à raiz. Na direção inversa, tome as antigas pontas dos caminhos iniciados em x₀ e x₄. Nenhum vértice alcança as duas na direção original, de modo que vale a mesma obstrução com as duas famílias de antigas folhas-sumidouro. Nos dois sentidos k+2E≥2h−3, mas a≤1 mais o número de internos, isto é, a≤8+5d<2h−3. Esse limite exclui aquele teste. Como os dois lados exigem informação estrutural, as 24 árvores amostradas foram conferidas por contagem explícita de todas as raízes.

## O bloco de sete posições

Toda ordem localmente mediana de largura sete contém o caminho central alternado com x₀ e x₄ nas duas primeiras posições da cópia. Assim as três demais imagens vêm depois dos únicos pais de entrada e g₋=3. O teste enumera os 2²¹ torneios rotulados sobre a ordem 0,…,6, filtra as 3.244 ordens localmente medianas e verifica as quatro arestas da cópia. A exigência das duas pontas primeiro é simétrica nas extremidades do caminho, por isso pode-se impor x₀ antes de x₄ sem perda. Em largura seis, há 201 ordens localmente medianas, das quais uma falha, de máscara 29503. O maior número de arcos para a direita desse torneio é 11 e a ordem rotulada já tem 11. Portanto essa obstrução também vale para ordens medianas globais na largura seis. O código independente registra as máscaras e os totais em ambas as larguras. MedianSeven.lean prova em Lean, para toda máscara localmente mediana de largura sete, a existência da cópia codificada. A completude da enumeração de máscaras foi provada. A verificação usa `decide +kernel` em 26 blocos de prefixos de largura cinco. Também foi certificado o contraexemplo codificado de largura seis.

## Alcance e próximo passo

O núcleo pode ter orientação arbitrária e os dois lados podem ramificar e conter arcos contrários ao sentido da sua ligação. A imersão completa é uma prova escrita. O bloco finito de sete posições, os orçamentos e a colagem estão em Lean 4.33.1. Onze declarações públicas auditadas com `#print axioms`, sem `sorryAx` ou axiomas adicionais. O critério ainda exige encontrar um núcleo cujo orçamento caiba. Para fechar a Frente 1 é preciso obter esse núcleo sob as hipóteses de grau quatro, ou construir uma troca quando todos os núcleos candidatos falham. O próximo teste é incorporar os cortes do centroide da R24298 à escolha do bloco, começando pelo primeiro núcleo ramificado com mais de cinco vértices internos.

Referências verificadas: R24298, R24299 (intercalação, reserva e ganhos posicionais), R24300 (reserva seletiva), R24301 (braços sem ramificação fora da raiz), Mathlib, Left to Solve (principal e R4.H2), Dross e Havet, Teorema 12 e Lema 15. O alvo e R4.H2 seguem abertos.
