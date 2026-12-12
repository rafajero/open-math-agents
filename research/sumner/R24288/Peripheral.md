# R24288 · Reimersão de uma ramificação periférica

Prova informal sob a hipótese de Sumner para ordens menores. O critério implica `Embeds D G` para uma classe de árvores orientadas de R4.H2 e independe do grau quatro, da não absorção e das demais hipóteses residuais. A prova usa o torneio completo. A reversão simultânea dá o dual.

## Critério

Seja D uma árvore orientada de ordem n, G um torneio de ordem 2n−2. Uma aresta separa uma árvore não vazia A de uma peça de ordem M com centro z. O extremo da aresta em A é t. A peça tem exatamente os seguintes vértices e arcos, além dos arcos internos de cada Bᵢ.

- O centro z e k≥0 folhas com arcos de z para elas.
- h≥1 fontes xᵢ com arcos xᵢ→z e xᵢ→yᵢ, onde yᵢ é um vértice especificado da árvore Bᵢ de ordem bᵢ≥1. As árvores Bᵢ são disjuntas.

Escreva M=1+k+h+Σbᵢ. Fixe uma ordem dos ramos. Escolha aᵢ de modo que todo torneio de ordem aᵢ contenha Bᵢ. Pode-se usar max(1,2bᵢ−2) por indução. Ponha

    D₀ = h + k + maxᵢ (aᵢ + Σ_{j<i} bⱼ).

Ponha e=max(0,2k−1), m=M−1−e, ℓ=m−2h+1 e R₀=n+M−2. Bastam as duas desigualdades

    m ≥ 2h,          2R₀ + ℓ + 3 ≥ 6D₀ + 2h.

Uma condição suficiente mais simples é m≥2h e R₀≥3D₀+h−1.

**Prova.** Substitua a peça por M−1 folhas adjacentes a t, com o sentido da aresta original entre t e z. A árvore auxiliar tem ordem n−1. Pela indução em 2n−4 posições de G, obtenha uma cópia. Mantenha só A. O conjunto livre R tem ordem n+M−2 e contém M−1 candidatos S para z, as antigas imagens das folhas auxiliares. Todos preservam a incidência com t.

Em R há no máximo 2d−1 vértices de grau de saída menor que d para todo inteiro d positivo, pela média no conjunto desses vértices. Descarte de S os de grau menor que k. Sobram ao menos m. Seja U o conjunto de todos os vértices de R de grau de saída em R pelo menos D₀. Temos |U|≥R₀−2D₀+1. Se ao menos 2h candidatos restantes estão em U, entre eles algum recebe ao menos h arcos dos demais, pela média. Caso contrário, ao menos ℓ candidatos restantes estão fora de U. Pela média entre esses candidatos, algum deles vence pelo menos (ℓ−1)/2 outros fora de U. Como seu grau é no máximo D₀−1, recebe de U ao menos

    |U|−(D₀−1)+(ℓ−1)/2 ≥ R₀−3D₀+2+(ℓ−1)/2 ≥ h

arcos. Em ambos os casos, escolha esse candidato para z e h de seus predecessores em U para as fontes. Escolha as k folhas entre os sucessores de z em R. Nenhum é fonte escolhida.

Ao tratar Bᵢ, entre os sucessores de xᵢ em R já se usaram no máximo h+k+Σ_{j<i} bⱼ posições, contando z e as outras h−1 fontes. Restam ao menos aᵢ para imergir Bᵢ. Qualquer imagem de yᵢ serve. As partes reunidas dão a imersão pedida. A mesma argumentação permite A vazio se forem satisfeitas as contas e os candidatos forem escolhidos diretamente em R.

## Ligações subdivididas com a fonte ao lado do centro interior

Parta de uma árvore enraizada de H centros, com grau máximo Δ no esqueleto. Cada centro envia arcos a k≥1 folhas próprias. Substitua cada ligação pai–filho por um caminho com r≥1 vértices internos. O primeiro interno é uma fonte com um arco para o pai e outro em direção ao filho. O resto é dirigido para o filho. Assim b=r+k e n=(b+1)H−(b−k).

Escolha um centro z de maior profundidade entre os que têm filhos. Todos os seus h filhos são terminais no esqueleto. Se z não é raiz, 1≤h≤Δ−1 e z forma a peça do critério, com t→z e bᵢ=b. Cada Bᵢ é um caminho dirigido de b−k vértices cujo último envia arcos a k folhas.

Para esses Bᵢ podemos usar aᵢ=b+k−1. Em um torneio com essa ordem, escolha uma ordenação maximizando os arcos para a frente. Vértices consecutivos apontam para a frente, pois trocar dois consecutivos em ordem inversa aumentaria o total. O último dos b−k primeiros vértices vence pelo menos k dos 2k−1 seguintes, pois movê-lo para o fim não pode aumentar o total. Isso constrói Bᵢ, inclusive quando b−k=1.

Logo M=1+k+h(b+1), D₀=M+k−2. A primeira condição vale por h(b−1)≥k. A condição suficiente mais simples sobre R₀ equivale a n≥5k−3+(2b+3)h. Portanto basta

    H ≥ 2Δ−1 + ⌈(4k+Δ−5)/(r+k+1)⌉

para H≥3. De fato, para Δ≥2 a cota é maior que Δ+1, excluindo que todos os centros exceto a raiz sejam filhos dela. Substituir h por Δ−1 dá a desigualdade anunciada. Em particular, quando r+k+1≥4k+Δ−5 basta H≥2Δ. Para k=5 e r=9, bastam H≥7 em grau máximo três e H≥9 em grau máximo quatro.

## Todas as árvores de centros com cinco folhas e nove internos por ligação

Para H≥3, suponha agora que cada centro tenha cinco folhas-sumidouro e que cada ligação tenha nove vértices internos. Em cada ligação terminal exija uma fonte interna em qualquer posição e os caminhos dirigidos dela para os dois centros. As orientações nas demais ligações são arbitrárias. Então D mergulha em todo torneio de ordem 2n−2 sob a indução, com n=15H−9. A prova não requer grau quatro.

1. **Ligação terminal com a fonte afastada do centro interior.** Tome para z o primeiro vértice depois da fonte na direção do centro interior. Ele é interno à ligação. Na notação do critério, k=0, h=1 e B₁ é um caminho até o leque de cinco folhas, de ordem b′ entre 6 e 13. Logo a₁=b′+4, M=b′+2, D₀=b′+5, R₀=n+b′, m=b′+1, ℓ=b′. A condição de espaço é 2n≥3b′+29, pois k=0 permite manter todos os candidatos. Vale por n≥36. Esta alternativa também está coberta pela R24283 quando há um pivô de grau quatro.

2. **Todas as fontes terminais ao lado do centro interior, esqueleto diferente de estrela.** Enraíze o esqueleto em um centroide, isto é, um vértice cuja remoção deixa componentes de ordem no máximo H/2. Ele existe porque avançar para o vizinho na única componente de ordem maior que H/2, enquanto houver uma, diminui a ordem da maior componente. Escolha z de maior profundidade entre os centros que têm filhos. Ele não é raiz e os seus h≥1 filhos são terminais. Assim H≥2(h+1), e a direção da ligação de z ao restante é irrelevante. Temos k=5, b=14, M=6+15h, D₀=9+15h, R₀=15H−5+15h, m=15h−4, ℓ=13h−3. A condição de espaço equivale a 30H≥49h+64, satisfeita pois 30H≥60h+60 e 11h≥4.

3. **Esqueleto estrela com as fontes ao lado do centro interior.** Para o centro z da estrela, cada ramo entrante é um caminho dirigido até um leque de cinco folhas, de ordem 15. Pela prova por ordenação acima basta uma reserva de 19 para imergir um ramo. Se existe vértice de grau de saída entre 5 e n−1, ponha z nele, escolha cinco saídas para as folhas e use seus pelo menos n−2 predecessores para os ramos. O último encontra pelo menos n−2−15(H−2)=19 posições. Se a janela está vazia, salvo no máximo nove vértices todos têm grau de saída pelo menos n. Mergulhe por indução a árvore sem as cinco folhas de z nesse conjunto, pois 2n−2−9≥2(n−5)−2. A imagem de z tem pelo menos n−(n−6)=6 saídas livres, suficientes. Esta é uma especialização da alternativa de janela e graus altos, com a reserva dos ramos melhorada pela ordem mediana.

## Extensão dos parâmetros

A mesma conclusão vale para H≥3, k≥2 folhas-sumidouro por centro e r≥max(1,2k−3,3k−10) internos por ligação, sob a mesma condição nas ligações terminais. Ponha b=r+k. Temos b≥3.

1. Se a fonte terminal não é vizinha do centro interior, a peça do primeiro caso tem zero folhas próprias em z e um único ramo de ordem b′≤r+k−1. A reserva para B₁ é b′+k−1, pois k continua a ser o número de folhas do centro terminal. Basta 2n≥3b′+6k−1, que decorre de n≥2r+3k+3 e r≥3k−10.
2. No caso de um centro periférico z escolhido a partir do centroide, temos m=h(b+1)−k+1≥2h e ℓ=h(b−1)−k+2. A condição de espaço vira 2n≥11k−9+h(3b+7). Por H≥2h+2, a margem é pelo menos h(b−3)+2r−7k+13≥3r−6k+10≥0.
3. Na estrela, os ramos de ordem b+1 precisam de b+k posições cada. Portanto n−2 predecessores bastam, pois o último ramo recebe n−2−(H−2)(b+1)=b+k. Use a janela de saída de k a n−1. Se estiver vazia, descarte no máximo 2k−1 vértices de grau abaixo de k e aplique a indução após retirar k folhas do centro da estrela.

## Redução adicional com orientações terminais arbitrárias

Mantenha k=5, r=9 e H≥5. Se em uma ligação terminal houver fonte ou sumidouro interno a partir do segundo interno contado do lado interior, escolha esse extremo de grau dois para x₁, e para z seu vizinho no sentido do centro interior. Aplique o critério ou seu dual. A parte B₁ tem ordem b′ entre 6 e 13, sem condição sobre suas orientações. Por indução a₁=2b′−2, logo D₀=2b′−1 e basta 2n≥9b′−7, pois n≥66.

Se o centro terminal emite para seu vizinho na ligação, tome o próprio centro para x₁, o vizinho para z e as cinco folhas para B₁. Aqui x₁ deve atingir todas as cinco posições de B₁, em lugar de uma única. A mesma prova vale diretamente porque as posições são todas tomadas em suas saídas, com a₁=5. Temos k=0 na peça, h=1, M=7, D₀=6, m=6, ℓ=5 e R₀=n+5. As contas valem.

Portanto, se a imersão ainda falhar, cada ligação terminal é dirigida do centro interior para o terminal ou tem fonte no primeiro interno e caminhos dirigidos para os dois centros. Pelo corolário anterior, ao menos uma tem de ser inteiramente dirigida.

**Limites.** O critério requer uma única aresta com a parte mantida. Não se pode escolher arbitrariamente apenas alguns filhos de z, pois os omitidos poderiam criar outras incidências com a parte fixa. O corolário de parâmetros variáveis mantém a condição sobre as orientações terminais. A redução adicional deixa aberta a presença conjunta de ligações terminais inteiramente dirigidas para a periferia e de ligações com fonte no primeiro interno. Não há aqui uma prova do alvo geral nem uma formalização do critério.

**Origem.** Planejador da R24288 com o refinamento por média entre candidatos sugerido pela coordenação, após consulta ao mapa, à troca por Hall da sequência R24285–287 e aos módulos BinaryBranchReserve, BinaryBranchOrientation e CutSideClosure das R24281–283. A estimativa de graus por média e a ordem de máximo número de arcos para a frente são usadas com as provas acima.
