# Sumner R24306 · Corte pendente, dois filhos e pivô de grau quatro

Alvo preservado. Todo torneio de ordem 2n−2 contém toda árvore orientada de ordem n≥2. A Frente 1 procura eliminar semigrau mínimo quatro sob as hipóteses de R4.H2. Usamos a indução sobre ordens menores (IH). Em caso de pivô de entrada quatro, invertem-se simultaneamente os arcos da árvore e do torneio antes de aplicar o critério com pivô. A via sem pivô vale nas duas situações diretamente. Não há prova de que toda árvore residual admita um dos cortes.

## Lema dos dois filhos, sem indução

Em qualquer torneio com s vértices, bastam

    s ≥ 2q+5   e   (s−2)(s−1−2q) > (2q+1)(q+1)

para achar x com arcos para dois filhos, cada um com q sucessores próprios, todos os 2q+3 vértices distintos. Veja Weighted.realize, inclusive escolha disjunta das folhas. A largura assintótica suficiente é (1+√3)q+O(1). Não afirmamos otimalidade.

Escreva d para grau de saída e H para os h vértices com d>q. Como no máximo 2q+1 têm grau ≤q, h≥4. Para y em H, sejam I os predecessores em H e t=|I|. Se t≥2 e 2d(y)+t>4q, há em I um z com predecessor x em I e pelo menos 2q−d(y) vitórias em I. De fato há no máximo uma fonte, e para déficit positivo a cota de grau baixo exclui no máximo 2(2q−d(y))−1 vértices. Essas vitórias são disjuntas das de y. Mesmo descontando y, z conserva q vitórias. A união tem tamanho ≥2q, portanto as duas listas admitem escolhas disjuntas. Nenhum filho vence x.

Sem a configuração, todo y com 2d(y)+t>4q+1 tem t≤1 e d(y)>2q. Há no máximo um desses excepcionais. Se x e y são excepcionais com x→y, x vence também outro z em H, pois h≥4. Os filhos y,z servem, pois mesmo descontando o outro filho y conserva 2q vitórias e z conserva q. A contribuição excedente do excepcional é no máximo 2(s−1−2q). Somando sobre H obtemos

    s(s−1) − 2(s−h)q + h(h−1)/2 ≤ h(4q+1) + 2(s−1−2q).

Como (h−2q−1)(h−2q−2)≥0 para h inteiro, segue (s−2)(s−1−2q)≤(2q+1)(q+1), contradição. Sharp e TwoStars conservam a etapa anterior, suficiente para q≥7 e 3s≥10q+6.

## Corte geral sob IH · prova escrita

Corte yz, com A de ordem m≥1 contendo y e B de ordem b≥3 contendo z. Troque B por b−1 folhas em y com o sentido de yz. A árvore de ordem n−1 imerge por IH. Solte as imagens W dessas folhas. Restam livres F de ordem m+2b−2, incluindo W. Qualquer ponto em W serve para ligar z a y.

Para uma lista de tamanhos j em ordem crescente, E é o máximo de zero e de j−2 menos a soma dos anteriores, sobre todas as posições. Colocando componentes em ordem decrescente, uma reserva igual à soma dos tamanhos mais E basta. Cada componente exige max(j,2j−2) lugares no instante de aplicação de IH e consome apenas j. Isso também vale em vizinhanças de âncoras distintas quando cada uma tem a mesma garantia inicial de lugares livres, pois cada uso elimina no máximo um lugar por vizinhança.

Para cada sinal r de saída ou entrada em z, U_r é a soma mais E dos tamanhos dos ramos de B−z nesse sentido. A arborescência de sinal r inclui z e todos os vértices alcançáveis de z seguindo apenas esse sentido. Tem a_r vértices, k_r pontas (uma se unitária) e largura suficiente π_r. Use a_r+k_r−1 pelo [Teorema 12 de Dross e Havet](https://arxiv.org/pdf/1812.05167), trivial para a unitária, ou o lema dos dois filhos quando aplicável. Escreva C_r=b−1+E dos componentes fora dessa arborescência em B.

Condições suficientes simultâneas

    π_+ + π_− ≤ b
    U_r = 0 ou U_r + C_r ≤ |F|, para cada sinal r.

Se algum w em W tem os dois graus em F pelo menos U_r, coloque z em w e aplique IH nos dois lados disjuntos. Senão W é coberto pelos dois grupos de grau r abaixo de U_r. Algum grupo contém ao menos π_r candidatos, pois |W|=b−1. Nele imerge a arborescência. Toda âncora tem grau oposto em F pelo menos |F|−U_r ≥ C_r. Cada componente exterior começa por arco de sentido oposto em relação à âncora. Descontam-se no máximo a_r−1 outras posições já usadas, restando a garantia de soma mais E. Isso conclui a extensão. A dicotomia e contas locais estão em Cut.lean.

Se M conta os vértices de B fora das duas arborescências, a_++a_−=b+1−M. Como U_r e C_r são no máximo 2b−4, bastam 3b≤n+6 e k_++k_−≤M+1.

## Variante própria da Frente 1

Para v de saída quatro, I=N⁻(v) tem 2n−7 vértices. Sob a hipótese de não imersão e IH, cada x em I tem sucessor comum com v, por FilteredFanWitness.common_scored_successor aplicado a uma folha-sumidouro. Retire duas folhas-sumidouro de B, mesmo de pais diferentes. Uma cópia do restante em I basta, pois uma folha vai em v e a outra em um sucessor comum de seu pai e v (Pivot.lean, restore_two).

Refaça o corte em I com b'=b−2≥3. A árvore auxiliar de ordem n−3 cabe por IH. Agora |W|=b'−1 e |F|=m+2b'−3. As mesmas condições exatas valem com esses valores e B podado. Em particular, se as duas folhas pertenciam à arborescência de saída e nenhum pai vira ponta, bastam 3b≤n+9 e k_++k_−≤M+3 na árvore original. As duas pontas retiradas não alteram M nem a arborescência de entrada.

## Verificação e limites

Cada tripla (d,p,q) denota um caminho de d arcos a partir de o até u, dois filhos de u e, em cada filho, p folhas de entrada e q de saída. No corte em u, b=3+2p+2q. A largura de entrada é 1. Execute python check.py com cores.py de R24305 ao lado na pasta irmã. Cada linha JSON representa um teste de perfil, com repetições possíveis entre baterias. Testes estruturais, sem enumeração de torneios e sem afirmar todas as hipóteses oficiais para cada perfil.

* 66 testes de largura passam. Em n=209 de R24305, (8,12,13) duas vezes, (9,1,2) e (1,4,30), o bloco de 53 vértices tem 52 posições, demanda anterior 54, intermediária 46 e atual 38. A via de corte vale sem pivô sob IH. Correção histórica adicional para saída quatro nas hipóteses de R24226, pois já existe pai terminal com apenas duas saídas.
* 672 testes mistos. Os critérios antigos com raiz fixa cobrem 567, o corte básico mais 59, a largura 4q mais 15 e a intermediária mais 31.
* 780 testes com dois ramos de controle. Com a largura intermediária restavam 132 e a poda cobriu 27. A soma ponderada cobre os 105 restantes, mas o controle (23,3,5) por si só já permite o novo corte. Evitar extrapolar desta amostra.
* 89 testes alterando o controle. Cinco cópias de (8,9,q), mais (23,1,5) e (1,4,30). Para 12≤q≤24 o corte ponderado funciona diretamente. Para q=25, n=499, a poda leva a q'=24 e s=68, com 66·19>49·25. Sem poda a margem máxima foi −6 em 998 escolhas de raiz e sentido e nenhum dos 996 cortes orientados passou na versão ponderada. Para q=26, n=509, a poda dá s=70 e 68·19=1292<1326. A largura suficiente é 71. Margem −6 nas 1018 escolhas, zero em 1016 cortes. Para 26≤q≤100 ficaram 75 falhas do teste implementado. Reabrir pela economia de uma posição ou por outra distribuição das folhas. Não há contraexemplo a Sumner.

Dezoito lemas auxiliares com Lean 4.33.1, apenas propext, Classical.choice e Quot.sound. A composição de imersões, o uso de IH e a cobertura dos perfis são argumentos escritos. Dependências locais Terminal de R24301 e ThreeLeafPin de R24272. Consultados também Mathlib, reduções R4, principal e R4.H2 do Left to Solve, R24226, R24284, R24290 e R24305. Sem reivindicação de prioridade bibliográfica.
