# Sumner R24301 · Pontas ordenadas e substituição de trecho terminal

Alvo original: todo torneio de ordem $2n-2$ contém toda árvore orientada de ordem $n\ge 2$. A rodada exclui classes auxiliares de contraexemplos, inclusive em R4.H2. A Frente 1 mista geral segue aberta.

## Pontas ordenadas por comprimento

Considere $k\ge 1$ braços que saem de uma raiz única, com comprimentos $d_i\ge 1$. Na ponta $i$, $p_i\ge 1$ folhas apontam para a ponta e $q_i\ge 1$ folhas saem dela. Forme a lista dos braços por comprimento crescente. Dentro de cada classe de comprimento pode-se escolher livremente a ordem. Um critério suficiente é que, para todo sufixo estrito dessa lista (os braços depois de uma ponta),

    soma de d_i no sufixo ≤ 2 × soma de q_i no sufixo.

Esta é uma prova escrita, sem hipótese de indução ou de semigrau.

Escreva c=1+Σd_i, P=Σp_i, Q=Σq_i. Corte a ordem mediana em blocos de tamanhos 2P+c−k−1, c+k−1 e 2Q. No bloco central execute o guloso do Teorema 12 de Dross e Havet para os caminhos. Fixe a ordem dos filhos da raiz antes de começar. Percorra as posições em ordem crescente, processando um vértice já colocado quando sua posição é atingida. Em cada comprimento e usado na lista, separe a quantidade prescrita de braços que acabam em e. Os primeiros braços cujos vértices de profundidade e forem processados acabam ali, até esgotar a cota. Os outros braços continuam. Dentro de e atribua os pares (p_i,q_i) na ordem escolhida. Uma ponta de profundidade maior fica estritamente depois das pontas de profundidade e: seu próprio ancestral na profundidade e foi processado depois de elas esgotarem a cota. O maior comprimento encerra todos os braços que o atingem.

Se o guloso falhasse antes de terminar, complete as decisões atribuindo comprimentos e pares remanescentes aos braços que ainda não acabaram. Um braço que passou por uma profundidade sem parar só pode ter avançado depois que a cota daquela profundidade se esgotou. Assim todo comprimento remanescente é pelo menos a profundidade de cada braço ativo, incluindo o filho que o algoritmo falhou em colocar. A atribuição preserva as decisões já realizadas. A execução, até a falha, coincide passo a passo com o guloso da arborescência fixa resultante. Ela tem c vértices e k pontas. O Teorema 12 garante sucesso em c+k−1 posições, uma contradição.

Para uma ponta v, cada posição posterior de um caminho pertence a um braço cuja ponta está depois de v. Esse braço contribui com no máximo d_i posições. A desigualdade de sufixo fornece t≤2e na Reserva de R24299, onde t conta as posições do núcleo depois de v e e conta as folhas-sumidouro de pontas posteriores. A Reserva, com δ=0 e um pai de entrada por braço, permite estender a cópia às folhas dos dois sentidos. O mesmo critério vale após inverter simultaneamente todos os arcos.

## Perfil de 192 vértices

São dois braços (7,1,2) e três (15,12,30). O último braço tem folga 2·30−15=45. Os dois curtos somam déficit 2·(7−4)=6. Todo sufixo não vazio termina no último longo, portanto a condição vale. Em ordem crescente, as somas d_i−2q_i por braço são 3, 3, −45, −45, −45. O perfil inteiro se imerge sem indução. O caso-limite p=1,q=2 do argumento alternativo de substituição fica dispensado nesse perfil.

## R24301 recuperada e auditada

[Argument.md](Argument.md) prova, sob Sumner nas ordens menores, a substituição de um trecho terminal y→x→t de comprimento dois quando a ponta recebe p folhas-fonte, emite q folhas-sumidouro e p≥q≥1. A direção da ligação entre x e y pode ser qualquer: na metade de reserva troca-se apenas o sentido das folhas virtuais em y, pois o lema do arco reservado recebe um conjunto W arbitrário. A metade de ordem mediana preserva integralmente a ligação no núcleo, qualquer que seja seu sentido. Inverter todos os arcos dá o caso x←t com q≥p≥1. A prova da composição é escrita. [Terminal.lean](Terminal.lean) formaliza a contagem de graus e a seleção do arco reservado. [Flexible.lean](Flexible.lean) preserva os três lemas auxiliares de Hall por prefixo do trabalho recuperado.

A condição estrita |W|>2q é necessária para o critério de arco reservado com base apenas nos tamanhos. Na igualdade, tome q−1=p≥1, um torneio regular L de ordem 2q−1, uma ponta b que domina L, e um conjunto arbitrariamente grande X acima de L. Ponha W=L∪{b}, e oriente X→b. Os vértices de L têm q−1 saídas em F=X∪W. Toda saída de W entra em L. Assim nenhum arco de W termina em um vértice com q saídas, embora F possa ser arbitrariamente grande. Isso obstrui o argumento local quando se conhece apenas W e F.

## Alcance e continuidade

O teste parte dos 304 perfis deixados sem conclusão pela R24300. O critério terminal, sob indução, cobre 303; o critério de sufixos cobre incondicionalmente o perfil residual de 192. Os 304 testes são de condições suficientes sobre perfis, sem enumeração de torneios. A cobertura anterior de 5.851 perfis dá 6.155 de 6.155 em conjunto, usando indução quando indicado. Em particular o perfil de n=70, dois (7,12,2) e três (1,1,7), está coberto pela substituição.

Próxima prioridade: levar o orçamento de sufixos a um núcleo que ramifica fora da raiz. A dificuldade é que as cotas podem mudar o número de filhos processados antes de se saber a forma do subramo. Buscar escolhas adaptativas que preservem a árvore fixa final e a capacidade de cobrar cada vértice de caminho a uma ponta posterior.

Referências consultadas: R24299 (Reserva), R24300 (caso por comprimento e decisões tardias), R24301 (rascunhos recuperados), Mathlib Finset, problema principal e R4.H2 no Left to Solve, Dross e Havet, Teorema 12 (https://arxiv.org/pdf/1812.05167). A prova de árvore inteira por ordem mediana fica como prova escrita. Os lemas Lean auditados sustentam a substituição, Hall e as desigualdades de sufixo.

