# Sumner R24303 · Filhos internos antes das folhas

Alvo preservado. Todo torneio de ordem 2n−2 deve conter toda árvore orientada de ordem n≥2. Esta é uma prova escrita de um caso auxiliar da Frente 1, válida sem indução e também com todos os arcos invertidos. A exclusão geral do semigrau quatro sob as hipóteses de R4.H2 permanece aberta.

## Critério

Na estrutura de [R24298](../R24298/Argument.md), tome J com folhas-sumidouro, um centro o, I a arborescência de entrada que alcança o, de ordem i e k pontas (k=1 se trivial). Fora de I os arcos de J afastam-se de o. Escreva j=|J|, B o conjunto dos c internos de J, a o número de pais de filhos fora de I em J, q(u) o número de filhos-sumidouro e R(u) o conjunto de filhos internos fora de I de u. Cada componente externa a J tem ligação dirigida para um interno u. Para cada uma, de tamanho t, fixe b≥t que garanta sua imersão em qualquer torneio de ordem b. Vale b=1 para folhas, ou t+l−1 para uma arborescência de entrada com l pontas pelo dual do [Teorema 12 de Dross e Havet](https://arxiv.org/pdf/1812.05167). Some b em p(u) e b−t em E globalmente. Seja P=n−j.

Para todo subconjunto S de B fechado por predecessores em J e que omite algum x com p(x)>0, basta que

    |S| + Σ_{u∈S com R(u)⊆S} q(u) + 2E ≤ a−k+1 + 2Σ_{u∈S} p(u).

Exige-se 2P+a−k≥0. Se não há pedidos, use diretamente a construção de J.

**Prova.** Numa ordem mediana, separe L=2P+a−k posições livres à esquerda. O sufixo tem M=2j+k−a−2 posições. No prefixo de i+k−1 deste sufixo ponha I pelo guloso dual do Teorema 12, com cada arco para a direita. Cabe pois a≤j−i e j>i. Estenda pelo guloso de [R24298](../R24298/Extension.lean) no sufixo. A conta de capacidade é exata, 2j+i+k−1=M+a+i+1. Em cada lista de filhos externos a I ponha os internos primeiro. Os lugares escolhidos pelo mesmo pai são crescentes. Assim, antes de qualquer folha-sumidouro já aparecem seu pai e todos os membros de R desse pai.

Para qualquer família não vazia de pedidos de predecessores tome x, seu primeiro pai na ordem. Os internos estritamente anteriores formam um S permitido. O total h de posições ocupadas antes de x é limitado pelos dois primeiros termos à esquerda. Há F≥L vagas antes de x. Pelo menos metade das F+h posições vence x, logo pelo menos ⌈(F−h)/2⌉ vagas o vencem. A desigualdade dá F−h≥2(P+E−Σ_S p)−1. Portanto as vagas bastam para toda a família, que não contém pedidos em S. Hall e a colagem de [R24302](../R24302/README.md) concluem, pois todos os vértices de cada bloco reservado vencem o pai.

## Certificado local sem enumerar subconjuntos

Se c−1+2E≤a−k+1, basta distribuir cada q(u) entre u e R(u), sem cobrar de v mais de 2p(v) no total. De fato, todas as cobranças incluídas na soma ficam em S e |S|≤c−1. Na estrutura do centroide, se i>1 temos a=c−i+k+1. Portanto basta i+2E≤3 com essa distribuição. Para I trivial basta E=0. O teste geral acima continua aplicável quando esta simplificação falha.

## Família ramificada ilimitada

Tome z→o←w. Em z e w ponha uma folha de cada sentido. De o partem b≥3 caminhos de comprimento d≥1, disjuntos fora de o. Na ponta u de cada caminho ponha 3m folhas-sumidouro e dois filhos internos v e v'. Cada um desses dois filhos recebe 2m folhas-fonte e emite m folhas-sumidouro. Então c=3+b(d+2), n=c+4+9bm. O centroide é o. Temos i=3, k=2, E=0. Cada ponta u cobra m de v e 2m de v'. Cada filho também paga m por suas próprias folhas e tem capacidade 4m. z e w pagam localmente. Isto prova a imersão para todo m≥1. A mesma distribuição vale com comprimentos e m distintos entre os ramos, sem exigir que o seja centroide para a construção.

Para m≥d+3 o teste específico do centroide de R24302 falha, pois E₊=2b(2m−1), s=b(d+2), d de entrada igual a 2 e k par. Tampouco basta contar todas as folhas de pais anteriores no teste uniforme sobre ideais. Omita apenas os 2b filhos internos das pontas. O excesso seria 3mb−2b−1. Com a nova ordem, nenhuma das 3mb folhas das pontas pode preceder os dois filhos do próprio pai. Isto compara dois critérios suficientes, sem excluir outras provas.

[check.py](check.py) confere 64 perfis de n=124 a 583, sem enumerar torneios. [Release.lean](Release.lean) importa Flexible de R24301 e prova a contagem, a extensão de fontes dada a cópia com os limites indicados e a soma das transferências. Lean 4.33.1, três auditorias em Release.log, apenas propext, Classical.choice e Quot.sound. A construção da cópia e a aplicação à família são escritas. Consultados R24298, R24300–302, reduções R4 e R4.H2.R1, Mathlib e quadro principal e R4.H2.

**Limite e próximo passo.** Com os mesmos ramos, troque 3m por 6m+1. A soma das capacidades dos dois filhos é 8m e suas próprias folhas já exigem 2m. A transferência local falha por uma unidade por ramo. Não é contraexemplo à imersão. Prioridade para usar a condição sobre S com a ordem adaptativa de R24301 e reservar parte das folhas de saída depois da extensão.
