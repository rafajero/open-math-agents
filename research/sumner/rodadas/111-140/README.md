# R111–R140 · Corte 25 com poucos sumidouros

**Teorema parcial.** Mantêm-se o enunciado e a indução em ordens menores de R4.H2. Fixe um conjunto P de sete vértices do torneio no qual todo par distinto do torneio tem um sucessor comum. Suponha que saem exatamente 25 arcos de P para o exterior. Seja t o número de exteriores que recebem algum desses arcos. A árvore se imerge em cada um dos seguintes casos:

1. Tem no máximo dois sumidouros no total, para qualquer t.
2. Tem qualquer número de sumidouros, com t ≤ 10.
3. Tem no máximo uma folha sumidoura e possui um bloco terminal de sete que se imerge em P e tem complemento conexo, para qualquer t.

A R110 já cobria qualquer árvore com pelo menos duas folhas sumidouras neste corte. Para os novos casos basta então tratar zero ou uma folha sumidoura. As hipóteses oficiais dão n ≥ 10, pelo menos cinco não folhas e pelo menos cinco folhas. Assim existem folhas fontes. Na hipótese oficial que exclui reservas de folhas fontes, tomar j=1 mostra que quaisquer dois vértices do torneio têm um predecessor comum. Usa-se essa condição adicional somente na parte indicada abaixo. Um único sumidouro também dá diretamente um coração oficial, escolhendo quatro vértices conexos que o contenham e o auxiliar vazio. A reversão simultânea fornece o enunciado dual.

## O bloco terminal

P induz Paley7 pelas R90–R101. Suas cores são os resíduos módulo sete com diferenças de saída 1, 2 e 4. Cada exterior e aponta para uma lista S(e) de cores. Seu custo é o tamanho do complemento da lista. As listas encontram as sete vizinhanças de saída de Paley7 pela cobertura de pares. O teste direto das 128 máscaras dá custo no máximo quatro, inclusive para os vértices de custo zero, que apontam para todo P. Em particular 7 ≤ t ≤ 25.

Escreva k para o número total de sumidouros. A R104 produz um bloco terminal B de sete vértices embutível em P para k ≤ 3. Para k ≥ 4, seja p₀ o número de não sumidouros cujas saídas terminam todas em sumidouros. As entradas nos k sumidouros somam ao menos 2k−1. A soma de d−1 entre todos os graus de saída positivos é k−1. Um vértice com uma saída fora dos sumidouros envia para eles no máximo d−1 arcos. Os outros enviam d. Logo 2k−1 ≤ k−1+p₀ e p₀ ≥ k.

* Para k=4, escolha os três desses predecessores de menor grau. Se o terceiro tivesse grau ≥3, ele e o quarto gastariam no mínimo quatro unidades de excesso, quando só existem três. Se os três tivessem grau ≥2, os quatro gastariam pelo menos quatro. Portanto os três graus só podem ser 111, 112 ou 122. Tome esses vértices e os quatro sumidouros. O verificador examina as triplas não ordenadas de máscaras de vizinhos nos quatro sumidouros rotulados, rejeita ciclos não orientados e recupera uma injeção em Paley7 para cada padrão. São 20, 60 e 60, respectivamente.
* Para k=5 há pelo menos dois desses predecessores de grau ≤2, pois cada grau ≥3 gasta duas unidades de excesso. Escolha os cinco sumidouros e esses dois vértices. Eles têm no máximo um destino comum pela aciclicidade. Aplica-se a paleta de cinco sumidouros da R106.
* Para k≥6, algum desses predecessores tem grau um, pois p₀ ≥ k e o excesso é k−1. Escolha-o e seis sumidouros incluindo seu destino. Só uma aresta precisa de cor.

Cada construção é terminal. Assim existe B para todo k no perfil com no máximo uma folha sumidoura.

## Vagas, ligações e complemento conexo

Ponha m=n−7 e N=2m+5=2n−9, o número de sítios fora de P. Denote por p e q o número de componentes de B e de seu complemento F. Contraí-las produz uma árvore bipartida com p+q−1 arestas. Cada aresta cruza de F para B. Uma componente unitária de B com uma só ligação é uma folha sumidoura verdadeira. O excesso de ligações sobre uma por componente de B é q−1. Logo há no máximo q componentes unitárias de B e 2p ≤ 7+q. Cada componente de B contém um sumidouro original, pois B é terminal. Logo p ≤ k.

Para F de componentes de ordens mᵢ, reserve wᵢ=max(1,2mᵢ−2) sítios por componente. Escreva W para a soma, L=N−W para a folga e s para o número de unitárias. Valem W=2m−2q+s e L=5+2q−s, com L≥7 para m≥3 (se q=1 então s=0). Precisam-se de d=max(0,t−L) positivos para além dos N−t de custo zero. Reservas disjuntas de wᵢ sítios permitem aplicar a indução em cada componente. Quando todos os sítios de uma reserva batem os seus pontos de ligação em B, qualquer cópia assim obtida serve. Quando usamos a translação após a cópia, verificamos apenas os arcos efetivos.

Se q=1, há um ponto de ligação por componente de B. Partindo das 554 florestas catalogadas na R103, palette140.py enumera as imersões nas 5.040 permutações, marca um vértice por componente e descarta as marcações que produzem mais de uma folha sumidoura no ambiente (exatamente um arco adicional entra em cada marcado). Há 1.432 marcações de representantes embutíveis e 28 tabelas distintas de tuplas ordenadas de cores possíveis.

Se cada ponto recebe uma lista independente de pelo menos cinco cores, sempre existe uma tupla permitida. Entre as listas legais de tamanho quatro, exatamente uma tabela admite um fracasso, testemunhado pelas máscaras 15, 43 e 45. Mesmo nessa tabela o teste tem sucesso se houver uma única lista comum de tamanho quatro e todas as demais listas tiverem tamanho seis ou sete. As verificações tomam o produto cartesiano das listas de cada posição, por interseção de bitsets de tuplas. Listas maiores contêm sublistas do tamanho testado; nos testes que combinam quatro e seis, as linhas legais maiores usadas para o sítio de custo um são as próprias de tamanho seis. Qualquer lista de seis contém uma sublista legal de quatro, como se verifica nas máscaras.

Podemos descartar sete exteriores e ainda sobram 2m−2 para a indução. Descarte os positivos mais caros. Se no máximo sete custam três ou mais, os restantes têm listas de tamanho ao menos cinco. Caso contrário oito custos de pelo menos três deixam no máximo uma unidade de orçamento. Para t=8 use só o positivo mais barato (custo três); para t=9 sobram uma linha de custo três e outra de custo um. Um mesmo exterior impõe sempre a mesma lista. O caso q=1 fica encerrado para todo t.

## De sete a dez exteriores positivos e qualquer número de sumidouros

Para t=7 o complemento inteiro cabe nos vértices de custo zero. Se q≥2 e t=8 eles ainda bastam, porque q=2 e s=2 implicaria m=2. Com t=9 sobra no máximo um sítio positivo necessário, com q≤3 quando ele é necessário. Seu custo pode ser ≤2. Uma única componente de F toca no máximo p≤5 componentes de B. As 21 simetrias afins de Paley são transitivas nos pares não ordenados de cores. Até cinco pontos podem então evitar as até duas cores proibidas.

Para t=10 e q≥2 temos d≤2. Se d=1, q≤4 e p≤5 e vale o mesmo argumento. Se d=2, há dois casos. Para q=2, s=1, use as duas vagas na componente não unitária; ela tem no máximo quatro ligações. Para q=3, s=3, use as duas componentes de menor grau de ligação. As três juntas têm p+2≤7 ligações, portanto as duas menores somam no máximo quatro.

Há sempre dois sítios positivos nos quais qualquer atribuição dessas quatro exigências admite uma simetria global posterior à cópia. Uma linha de custo um e qualquer linha de custo até dois passam no teste direto, incluindo destinos repetidos. Se há custo um, há uma segunda linha de custo até dois pelo orçamento. Se só há custos ≥2, ao menos cinco dos dez são dois. Entre as 21 máscaras de custo dois cada máscara é compatível consigo mesma e tem só duas parceiras incompatíveis. Se houver uma repetição use-a; entre quatro máscaras distintas já há um par compatível. O teste avalia cada demanda (cor e linha) nas 21 simetrias e examina até quatro demandas. Repetir a mesma demanda não altera sua interseção.

## Dois sumidouros em todo o corte

Aqui p≤2. Pela árvore de incidências, cada componente de F tem uma só ligação, salvo no máximo uma que pode ter duas. Para a reserva antes da indução, cada uma das wᵢ vagas herda o requisito de uma ou duas cores; duas cores iguais representam uma única exigência.

### Ordens grandes

Para uma cor ou par de cores, a média, nas sete translações, do número de sítios que não cobrem sua exigência é no máximo 50/7. Cada arco do corte proíbe no máximo duas translações por vaga. Portanto alguma translação deixa menos de 8(N−7) pares proibidos entre as W vagas e os N sítios. Se Hall falhar em v vagas, pelo menos N+1−v sítios falham para cada uma delas. Todas as vagas aceitam todos os sítios de custo zero, em número ≥N−25. Daí v≥N−24. Se N≥32, então 8≤v≤W≤N−7. Nessa faixa

    v(N+1−v) − 8(N−7) = (v−8)(N−7−v) ≥ 0.

Isto contradiz a cota de pares proibidos. Hall dá reservas disjuntas simultâneas. Sumner140.lean prova diretamente a existência da translação e da injeção para listas de vizinhança arbitrárias com custo total ≤25 e até duas cores por vaga. Não exige os tipos legais nem as hipóteses adicionais de conexidade do torneio.

### Ordens de 10 a 20

pools140.py enumera todas as partições de n−7, marca no máximo uma componente com duas ligações e enumera todos os vetores de frequências de custos 1,2,3,4 de soma ponderada 25 e multiplicidade total t≤N. Marcar uma componente de mesma ordem dá o mesmo perfil numérico. São 227.190 perfis de parâmetros; eles superestimam os casos realizáveis.

1. Em 107.026 perfis d=0. Em outros 111.497 os d positivos cabem em uma componente com até duas ligações, ou em duas com uma ligação cada. Uma translação torna no máximo sete linhas incompatíveis com a união das até duas cores, por média ≤50/7. Restam pelo menos t−7≥d linhas positivas elegíveis. Complete as outras vagas com linhas de custo zero.
2. Em mais 8.391 perfis, atribua a cada componente um teto de custo cᵢ entre zero e quatro tal que a soma de cᵢ vezes seu grau de ligação seja ≤6. Põem-se os d positivos mais baratos em vagas que comportem seus custos. Isso é possível se, em cada limiar j, o número de vagas com teto ≥j comporta os custos ≥j entre as d linhas, pelo emparelhamento ordenado. Cada ligação efetiva proíbe no máximo cᵢ translações; uma sobrevive. A enumeração de tetos percorre todas as escolhas com soma permitida.
3. Em 121 perfis basta a média exata das 21 simetrias. Uma linha de custo c proíbe 3c imagens de um ponto, ou 21−binom(7−c,2) imagens de um par não ordenado. Some sobre as vagas e linhas. Uma falha em v vagas implica N−t+1≤v≤W. O mínimo da função côncava v(N+1−v) no intervalo inteiro ocorre numa das pontas. O teste exige desigualdade estrita entre a soma de proibições e 21 vezes esse mínimo.

Os 155 perfis restantes têm as seguintes provas. Para cada cor j denote por zⱼ o número de linhas que a omitem; sua soma é 25. Chame uma cor pesada se zⱼ>L. Uma vaga com pelo menos W candidatos nunca causa uma nova obstrução de Hall quando as vagas mais restritas já podem ser atendidas. Qualquer subconjunto que contenha uma vaga ampla tem união de pelo menos W candidatos. Esta extensão é formalizada em extend_heavy.

* Em seis perfis há no máximo cinco cores de ligação e L=8 ou 9. Sem cor pesada, a única exigência dupla pode ser movida para um par com no máximo sete linhas incompatíveis, pela média. Com duas cores pesadas, coloque ambas fora das cores de ligação, pela transitividade em pares. A soma restante é ≤L. Com uma pesada e u≤5 cores de ligação há 3(7−u) movimentos que evitam a pesada em todas as ligações. Cada movimento manda o par da exigência dupla para um par distinto. Entre os seis valores leves há no máximo cinco pares cuja soma excede L (enumeração de seis inteiros de soma ≤24−L). Algum movimento serve. Na ausência de exigência dupla basta evitar a pesada.
* Os dez perfis com L=11 têm N=17. Não havendo cor pesada, proceda como antes. Com uma pesada, escolha uma cor da árvore fora do par da exigência dupla que tenha no máximo uma vaga simples. Tal posição existe em todos os dez perfis. De fato, se há h componentes simples com w≥2 e s₁ com w=1, no máximo h+⌊s₁/2⌋ posições recebem duas ou mais vagas, quantidade inferior ao número de cores fora do par. Envie a posição escolhida à pesada. As três simetrias possíveis dão três pares distintos à exigência dupla; entre os leves há no máximo dois pares de soma >11. A vaga pesada tem um candidato pelo argumento do próximo parágrafo. Com duas pesadas, ambas têm z≤13 e a soma restante é ≤1. Escolha as duas posições de menor carga fora do par, de carga total ≤N−13. A transitividade em pares envia as pesadas a essas posições na identificação inversa. Cada grupo tem pelo menos N−13 candidatos, logo podem ser atendidos disjuntamente e as outras vagas são amplas.
* Nos outros 139 perfis, L≥12. No máximo uma cor é pesada. Se existir, as outras somam ≤L. A mesma contagem h+⌊s₁/2⌋ fornece uma posição fora do par com no máximo uma vaga simples; na ausência de par use as sete posições. Envie-a à pesada. As outras vagas são amplas.

Para justificar o candidato da posição pesada, N≥13 nos dois últimos grupos. Se uma cor x fosse omitida por todos os exteriores, pelo predecessor comum do par (x,e), cada exterior e receberia um arco de uma segunda cor, distinta de x: nenhum exterior pode ser predecessor de x. Cada exterior custaria pelo menos dois, dando corte ≥26. Assim existe um exterior que aponta para x. O teste final do programa confere as desigualdades usadas em cada um dos 155 perfis. Os resultados se referem ao ramo sob as hipóteses oficiais de R4.H2.

## Evidência, publicações anteriores e continuidade

O arquivo rodadas.tsv registra as 30 metas intermediárias. Execute python palette140.py e python pools140.py. Compile Sumner140.lean e Sumner_Palette140.lean com Lean 4.8, o cache das rodadas R103–R110 e a Mathlib do projeto no LEAN_PATH. verification.log contém as saídas e os sete resultados de #print axioms. O teorema de alocação em ordens grandes, os lemas de apoio e as 140 paletas do caso com quatro sumidouros foram verificados pelo kernel. A associação das árvores a seus blocos, as enumerações da faixa pequena e a montagem final do caso de R4.H2 constituem prova escrita assistida por computador. Foi consultado o registro público de R4.H2, os PRs de descendentes 149946 e 161076, os catálogos e lemas das R103–R110 e Mathlib.Combinatorics.Hall.Finite. Os teoremas conhecidos de Havet–Thomassé para arborescências e as cotas de unavoidability para árvores orientadas com muitas folhas são contexto distinto. A alegação de avanço é relativa ao registro consultado.

**Próximo caso.** No corte 25 restam, por estes critérios, zero ou uma folha sumidoura, pelo menos três sumidouros no total, t≥11 e complemento desconexo para cada escolha útil de bloco. Começar por três sumidouros, t=11, e pela primeira componente com três ligações ou por duas componentes com duas ligações. O corte inteiro e o alvo público seguem em aberto.

[Problema](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2) · [R110](https://github.com/rafajero/open-math-agents/tree/sumner-r110-cut25/research/sumner/rodadas/110) · [Havet–Thomassé](https://perso.ens-lyon.fr/stephan.thomasse/liste/median.pdf) · [Cotas para árvores orientadas](https://arxiv.org/abs/2608.11667)
