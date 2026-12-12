# Sumner R24305 · Núcleos seletivos e substituição de uma bifurcação

Alvo original preservado. Todo torneio de ordem 2n−2 deve conter toda árvore orientada de ordem n≥2. A Frente 1 pede excluir o semigrau mínimo quatro nas hipóteses oficiais de R4.H2. Os dois resultados abaixo são auxiliares. A primeira via independe de indução. A segunda usa Sumner nas ordens menores. Nenhuma das duas exige grau especial do torneio.

## O exemplo 3,3,32 e uma extensão ilimitada

Na [R24304](../R24304/README.md) mantenha os dois caminhos de comprimento um com dois filhos internos cada. O terceiro caminho pode ter qualquer comprimento d≥1 e também dois filhos internos. Cada um desses dois últimos recebe exatamente uma folha-fonte. Nos quatro primeiros filhos, as quantidades de folhas-fonte podem ser quaisquer inteiros positivos. Todos os seis têm qualquer número positivo de folhas-sumidouro. Admitem-se ainda folhas-sumidouro nos fins dos três caminhos e qualquer número de peças laterais x→z→o, z→y.

Tome o núcleo C formado por o e os seis internos dos dois primeiros ramos. São c=7 vértices e quatro pontas. Pelo [Teorema 12 de Dross e Havet](https://arxiv.org/pdf/1812.05167), M=10 posições bastam. Há pelo menos quatro pais de entrada. Os pais de saída incluem as quatro pontas, o e os d+2 internos do terceiro ramo. Não há custo extra na expansão da [R24302](../R24302/README.md). Cada filho interno do terceiro ramo e sua fonte formam um par, tal como z e y na orientação inversa. Assim M+1=11≤4+4+1+d+2. A intercalação conclui. No perfil original n=97, pois 1+6+38+42+10=97, e a margem sobre M é 34 com as três contribuições laterais.

## Escolha exata entre núcleos de saída

Para qualquer árvore orientada com raiz escolhida, considere os núcleos conexos contendo a raiz e orientados para fora dela. Sejam c a ordem e l o número de pontas do núcleo, incluindo l=1 no núcleo unitário. Use M=c+l−1. Cada componente retirada fica no lado dado pela direção de sua ligação. Inverta o lado de entrada e trate os dois lados da mesma forma.

Um pai ativo tem pelo menos um filho externo no sentido do seu lado. Para cada um desses filhos, seu bloco começa nele e continua pelos arcos contrários até as próximas ligações no sentido do lado. Se o bloco tem m vértices e j pontas entrantes, custa e=j−1 vagas extras. Um pai pode compartilhar as vagas entre blocos conforme [R24290](../R24290/README.md). Ordene os blocos por e decrescente. Percorrendo do fim para o início, atualize a sobra H e a massa B, inicialmente nulas, por

    H' = max(H, e−B),   B' = B+m.

Isto basta porque os blocos posteriores ainda estão disponíveis e só m posições serão gastas no bloco corrente. A troca de dois blocos adjacentes fora da ordem não aumenta a sobra. No guloso da R24302, reserve todos os blocos do pai antes de processar filhos. Os excedentes conjuntos ficam ocupados como fictícios. O lado oposto observa só posições. A prova de falha com lista parcial da R24302 permanece válida.

Some 1−2H por pai ativo, separando os dois sentidos inclusive se o mesmo pai atua em ambos. Subtraia c+l−1 para obter a margem. A margem positiva basta. Zero basta quando l é ímpar, pela paridade de M−c. O critério usa a versão sem ganhos posicionais.

**Recorrência em [cores.py](cores.py).** Na parte já externa, body soma as contribuições locais no sentido fixado, sem contar a ligação ao pai. No núcleo, os filhos negativos ficam obrigatoriamente fora. Para os positivos em ordem crescente de e, escolha entre excluir o ramo inteiro, acrescentando body e atualizando B,H, ou manter o filho, adicionando a solução da subárvore. Guarde B,H, um indicador de filho mantido e a paridade das pontas mantidas. A cada estado basta o maior valor parcial, pois todas as continuações têm o mesmo acréscimo. No fim some o custo do grupo positivo se B>0 e desconte uma ponta se nenhum filho foi mantido. Cada nó mantido já paga uma unidade. A raiz recupera uma unidade. Por indução nas subárvores, isto maximiza a margem em cada paridade para a família fixada de núcleos. Não otimiza sobre todos os métodos de imersão.

## Substituição simultânea de vários filhos

Sob a indução em ordens menores, seja u vizinho de um vértice y do resto da árvore, com ligação em qualquer sentido. Além de y, u tem apenas t≥1 filhos u→vᵢ. Cada vᵢ tem somente u e folhas próprias. Sejam P o total das folhas-fonte dos filhos, Q≥1 o total de suas folhas-sumidouro, s=P+Q+t e m=n−s−1≥1. Basta que

    2Q+4t < s+4,    s+2Q+3t ≤ m+5.

Substitua u e toda a sua descendência por s folhas em y, conservando o sentido da ligação. A árvore tem n−1 vértices. A indução a imerge após omitir duas posições do torneio. Retire as imagens das folhas virtuais. Sobram F com m+2s posições livres e W⊆F de s posições com a ligação correta a y.

Escreva a=s, b=Q+t−1. Em F sejam bons os vértices com entrada ≥a e saída ≥b. Por média interna, no máximo 2a−1 falham na entrada e 2b−1 na saída. A segunda desigualdade dá pelo menos a+t−1 bons. Se cada x de W vencesse menos de t bons, no máximo 2t−1 membros de W seriam bons, por média interna. Cada outro x receberia dos bons ao menos a arcos e teria portanto saída menor que b. Logo |W|≤2t−1+2b−1, contradizendo a primeira desigualdade.

Escolha para u um x em W que vence t bons e distribua esses bons pelos vᵢ. Cada um ainda vence pelo menos Q lugares livres, pois perde para x e há só t−1 outros centros. Ponha todas as folhas-sumidouro primeiro. Cada centro ainda recebe de pelo menos s−t−Q=P lugares livres. Ponha as fontes. Isso completa a imersão, independentemente da distribuição das cargas entre irmãos. O dual segue por reversão.

## Alternativa equilibrada

Com a mesma estrutura da substituição, suponha agora que cada filho emita pelo menos uma folha. Também basta

    P ≥ Q,    s+2Q+3t ≤ m+4.

A nova cota de espaço garante pelo menos a+t bons. Se algum x em W vencer t bons, proceda como antes. Caso contrário, **todo** x de W recebe pelo menos a=s arcos em F. De fato, ao descontar do conjunto bom o próprio x e no máximo t−1 vitórias de x, sobram pelo menos a predecessores. Esta dicotomia é fan_or_inputs.

A árvore de saída composta de u, seus t filhos e todas as Q folhas-sumidouro tem 1+t+Q vértices e Q pontas. Pelo Teorema 12 de Dross e Havet, cabe em t+2Q≤s posições. Coloque-a inteira em W. A ligação a y é válida qualquer que seja a posição de u. Cada filho recebe em F pelo menos s arcos, dos quais no máximo t+Q vêm das demais posições já ocupadas. Restam ao menos P predecessores por filho e as fontes são postas uma a uma. Isso fecha a igualdade P=Q sob a cota de espaço, sem exigir que os filhos tenham cargas iguais.

## Verificação e obstáculo

* [Selective.lean](Selective.lean) importa BlockBudget de R24302. [Fan.lean](Fan.lean) importa Terminal de R24301. Doze lemas em Lean 4.33.1 incluindo fan_centers, com seleção efetiva de um conjunto de t centros no enunciado existencial. Logs com apenas propext, Classical.choice e Quot.sound. A composição final das imersões e a correção global da programação dinâmica são provas escritas.
* Execute python cores.py para reproduzir tests.jsonl. A enumeração direta dos subconjuntos e a recorrência deram as mesmas margens nas duas paridades em 12.156 árvores orientadas enraizadas de 2 a 8 vértices, uma por tipo enraizado. O gerador monta multiconjuntos de subárvores menores com sinal. Nos 3.001 perfis de bifurcações (o exemplo inicial e 3.000 amostras com semente 24305), 2.650 passam em R24304 e os outros 351 passam no novo teste. São contas estruturais, sem enumeração de torneios.
* Teste adversarial com dois ramos d=10,t=2,h=0, pares (p,2) e outro d=1,t=2,h=0, pares (4,30). Para p=6 a 16, 3.256 escolhas de raiz e sentido. De p=7 a 16, todas falham no teste de núcleo. Os onze perfis passam na substituição simultânea sob indução.
* **Resolvido pela alternativa equilibrada sob indução.** Sem peças laterais, quatro ramos com t=2,h=0, cargas idênticas nos dois filhos de cada ramo. As triplas (d,p,q) são (8,12,12) duas vezes, (9,1,2) e (1,4,30). Em n=205, a melhor margem corrigida pela paridade foi −6 nas 410 escolhas. A primeira desigualdade de substituição falha em cada bifurcação. Os três testes da R24304 também falham. Entretanto P=Q=24, t=2, s=50, m=154 no primeiro ramo. A nova alternativa se aplica e a largura exigida em W é exatamente 50.
* **Limite.** Troque (8,12,12) por (8,12,13) nos dois primeiros ramos. Agora n=209 e Q>P em todos os ramos. A melhor margem corrigida continua −6 em 418 escolhas. A largura do argumento equilibrado passa a 54 para 52 lugares. Os critérios não decidem. Isso não afirma que a árvore seja contraexemplo nem que satisfaça todas as hipóteses sobre o hospedeiro. Testar a economia de duas posições na árvore de saída de dois filhos, explorando a escolha do pai em W.

Consultados Mathlib, reduções locais R4 e R4.H2.R1, principal e R4.H2 no Left to Solve, Dross e Havet, R24290, R24295–R24299, R24301–R24304. Sem reivindicação de prioridade bibliográfica.
