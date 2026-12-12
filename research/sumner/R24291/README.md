# Sumner R24291 · Ramificações em vários níveis

A Frente 1, semigrau mínimo quatro em [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2), permanece aberta. As provas escritas abaixo fornecem famílias suficientes para a conclusão de Sumner em torneios quaisquer. Não se reivindica prioridade bibliográfica.

## Consequência para Sumner

Tome uma árvore enraizada com B≥1 centros de ramificação e P pontas. Cada centro tem pelo menos dois filhos. Oriente tudo para a raiz. Substitua cada ligação entre centros por um caminho de duas arestas e cada ligação a uma ponta por um caminho de comprimento pelo menos três, preservando a orientação. Chame o núcleo resultante de A. Denote por E o número de centros que têm algum centro filho. Em pelo menos 2E+2 vértices distintos de A acrescente quantidades positivas arbitrárias de folhas-sumidouro. Se n é a ordem final, a árvore resultante cabe em todo torneio de ordem 2n−2. Vale o dual global.

Em particular, basta acrescentar folhas a todos os centros e a todas as pontas. De fato, B+P−1≥2B e E≤B−1. Não há restrição de profundidade ou de número de filhos além dos mínimos indicados. A [R24290](../R24290/README.md) continua mais flexível para uma estrela quanto às orientações das ligações.

**Prova.** Por [Branch.md](Branch.md), A de ordem t cabe em qualquer torneio de ordem t+E. Usamos a seguinte redução geral para transformar essa cota na conclusão. Se H é o número de pais com folhas acrescentadas, crie uma fonte fictícia com t+E filhos, dos quais t representam os vértices de A e E são fictícios. Conserve as folhas acrescentadas com seus respectivos pais e omita os arcos internos de A. A arborescência de saída tem n+E+1 vértices e n+E−H folhas de saída. Pelo [Teorema 12 de Dross e Havet](https://arxiv.org/pdf/1812.05167#page=5) basta

    (n+E+1)+(n+E−H)−1 = 2n+2E−H ≤ 2n−2.

Na primeira etapa do algoritmo do teorema, as posições dos filhos da fonte estão determinadas antes de decidir a ordem desses filhos, como no Lema 15 do artigo. Faça a imersão de A nas t+E posições, atribua as sobras aos filhos fictícios e prossiga com a ordem assim escolhida. Ao final descarte a fonte e os vértices fictícios. As folhas acrescentadas têm as incidências requeridas e os arcos de A já foram garantidos. A prova da redução serve para qualquer núcleo com cota t+E.

**Extensão.** Para ligações entre centros de comprimentos pares 2q, intercale q−1 centros unários. A prova de Branch.md exige pelo menos dois braços apenas nos centros terminais para assegurar o tamanho mínimo de cada subárvore. Os centros inseridos têm um filho ramificado, portanto o custo passa a E'=E+Σ(q−1). É preciso conferir 2E'+2≤H. Não se afirma essa desigualdade automaticamente.

## Duas construções e o que falta

* [Argument.md](Argument.md) trata uma cadeia de h centros a distâncias arbitrárias ≥2, com braços de entrada ≥5. A cota t+h−1 permite aplicar a redução acima com H≥2h. O primeiro passo é uma aranha sem custo e com raiz prescrita no fim de uma ordem mediana.
* [Branch.md](Branch.md) permite vários filhos ramificados simultâneos. A proteção da última saída disponível para cada candidato é essencial. A prova aceita uma posição extra por centro com filho ramificado. Os dois critérios são alternativos.
* A indução não cobre a orientação geral de R4.H2. Em particular não garante que um bloco se ligue por um caminho dirigido de três arestas exatas. Próxima prioridade é controlar a imagem da raiz ao alongar a ligação e testar a invariância do grau máximo exigido na recursão. Outra lacuna é o orçamento quando há poucos pais de folhas.

## Verificação

Lean 4.33.1, 22 lemas auxiliares auditados. ExtendEnd formaliza a inserção de vértices preservando a extremidade na região exigida. MedianSupply verifica as desigualdades de deslocamento e a reserva de uma ligação. BranchBudget verifica a contagem dos candidatos ameaçados, a escolha protegida, os saldos e a aritmética da fonte fictícia. A decomposição dos blocos, a construção recursiva e o uso do Teorema 12 são provas escritas. Logs junto às fontes.

Execute cada script com Python. As verificações finitas checam arcos e injetividade nas instâncias geradas.
* pilot.py testa uma variante que aloca as porções na ordem direta. São 32.768 torneios rotulados de ordem seis para um caminho e 600 cadeias geradas. A ordem direta não assegura p≥4j. Os sucessos empíricos não justificam esse passo.
* chain.py testa outras 120 cadeias com a ordem inversa demonstrada e verifica p≥4j. Os scripts verificam as condições de sufixo e de oferta necessárias aos blocos, sem exigir um otimizador global de ordem mediana.
* branch.py testa 500 núcleos ramificados gerados, de ordem de torneio até 452, com 1.331 blocos mistos e 466 blocos inteiros no lado das saídas. A troca excepcional de sumidouro no bloco misto não ocorreu na amostra. Um teste adicional dirigido em dez vértices acionou e validou a troca com um centro unário acima de dois braços.
