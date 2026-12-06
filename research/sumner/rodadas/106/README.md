# R106 · Bloco terminal de sete para cinco ou mais sumidouros

**Teorema auxiliar.** Seja T uma árvore orientada finita com exatamente duas folhas sumidouras e pelo menos cinco sumidouros no total. Existe um conjunto B de sete vértices fechado por sucessores cuja floresta induzida se imerge no torneio de Paley de ordem sete, com diferenças 1, 2 e 4 módulo sete. Não é necessário excluir corações para este lema. Com cinco sumidouros, B contém os cinco e dois predecessores. Com seis, contém os seis e um predecessor. Com sete ou mais, basta escolher sete sumidouros.

**Aplicação a Sumner.** Nas 50 classes excepcionais do corte 24 com sete pais da R102, sob a hipótese indutiva de R4.H2, a colagem da R103 coloca B nos sete pais P e o restante em Q. As R103–R105 trataram respectivamente zero, um e dois sumidouros internos sob as hipóteses da redução. Esta rodada encerra todos os números restantes de sumidouros internos para árvores com exatamente duas folhas sumidouras nessas classes. Vale o dual por reversão simultânea. A conclusão não abrange os demais hospedeiros de R4.H2.

## 1. Censo solicitado

Partimos dos cinco sumidouros originais. Para ampliar um conjunto terminal menor que oito, escolhemos um sumidouro do complemento. Ele tem ao menos uma saída no conjunto anterior e no máximo uma em cada componente, pela ausência de ciclos na árvore subjacente. Todo bloco encontrado continua terminal na árvore inteira, inclusive se omitir sumidouros. O verificador da R104 verifica que cada extensão ganha um bloco ou é uma cópia de um representante da tabela seguinte.

| Ordem inicial | Representantes | Extensões rotuladas | Com bloco | Representantes restantes na ordem seguinte |
|---:|---:|---:|---:|---:|
| 5 | 1 | 31 | 0 | 5 |
| 6 | 5 | 114 | 77 | 13 |
| 7 | 13 | 131 | 91 | 20 |

## 2. Reposição dos predecessores e encerramento do censo

Dos vinte representantes de ordem oito, quinze são conexos e cinco têm duas componentes. Denote o conjunto terminal por A e seu número de componentes por c. Dentro de A há |A|−c arcos. Todos os vértices fora de A têm saída positiva, pois os cinco sumidouros estão em A. As saídas de origem fora de A somam |T|−|A|+c−1, de modo que o excesso acima de uma por vértice é c−1.

Marque os três sumidouros internos, incluindo aqueles que já tenham grau pelo menos dois. Em cada sumidouro marcado escolha predecessores externos distintos até atingir grau dois. Complete também cada folha sumidoura isolada até grau um. Se c=1, todo predecessor escolhido aponta apenas para seu sumidouro. Se c=2, existe um único vértice externo com duas saídas. Ele pode fornecer zero, uma ou duas incidências escolhidas. Quando fornece uma, descartamos esse vértice inteiro e testamos o bloco usando os demais. Quando fornece duas, os dois destinos estão em componentes distintas, do contrário as duas arestas fechariam um ciclo. Nesse caso conservamos o vértice com as duas saídas. Assim, cada modelo testado é um conjunto terminal realizável dentro da árvore correspondente às escolhas. Para a prova basta que cada árvore admita um dos modelos, inclusive quando a lista contém escolhas redundantes.

| Componentes | Incidências escolhidas no vértice de duas saídas | Testes | Com bloco |
|---:|---:|---:|---:|
| 1 | Não há tal vértice | 134 | 134 |
| 2 | 0 | 46 | 46 |
| 2 | 1 | 147 | 147 |
| 2 | 2 | 93 | 93 |

Todos os 420 modelos receberam uma imersão explícita. Portanto não sobrou um caso para testar o coração de R4.H2. O verificador independente em C++ examinou as 276 extensões e os 420 modelos, totalizando 696 entradas, 588 positivas e 108 negativas. Inspecionou 2.389 subconjuntos terminais.

## 3. Prova por contagem para ordens arbitrárias

Sejam K o conjunto dos k sumidouros, I o número de arcos que chegam a K e L o número de vértices com uma ou duas saídas, todas em K. Há exatamente duas folhas em K, de modo que I ≥ 2k−2. Para cada vértice de grau de saída d>0 escreva t para o número de suas saídas em K. Se ele tem uma saída fora de K, então t≤d−1. Se todas as saídas chegam a K e d≥3, então 2t≤3(d−1). Se todas chegam a K e d=1 ou 2, então 2t≤3(d−1)+2. Somando e usando que T tem |T|−1 arcos, obtemos

    2I ≤ 3(k−1)+2L.

Assim L≥2 quando k=5 e L≥3 quando k=6. Escolha dois desses vértices no primeiro caso e um no segundo. Todos os seus sucessores estão em K e no máximo dois destinos precisam ser atendidos por vértice. Dois dos predecessores escolhidos têm no máximo um sucessor comum, pois dois sucessores comuns formariam um ciclo não orientado de comprimento quatro.

Para k=5, mande os predecessores para as cores 0 e 1 em Paley7. As cores disponíveis para os cinco sumidouros são 2 a 6. A cor 0 atinge 2 e 4 dentre as disponíveis, e a cor 1 atinge 2, 3 e 5. Se ambos os predecessores têm um sucessor comum, mande-o para 2 e distribua os seus eventuais outros sucessores por 4 e 3. Se os conjuntos de sucessores são disjuntos, use 2 e 4 para o primeiro e 3 e 5 para o segundo. Complete a bijeção livremente nas cores restantes. Para k=6 coloque o único predecessor na cor 0, seus até dois sucessores entre 1, 2 e 4 e os demais sumidouros nas cores livres. O conjunto obtido tem sete vértices e é terminal. Esta segunda prova independe do censo de ordem oito.

Em cada uma das 50 classes da R102 vale Q→P e |Q|=2(n−7)−2. O complemento de B é uma floresta de ordem n−7≥2 nas hipóteses oficiais. Estendê-la a uma árvore na mesma ordem permite aplicar a indução de R4.H2 em Q. A colagem preserva também os arcos entre as partes.

## 4. Formalização, limites e continuidade

* Sumner_Census106.lean e census106.py verificam as transições e as reposições. O script reproduz os arquivos finitos Five5 a Five8 e o insumo da auditoria em C++.
* Sumner_Count106.lean prova a dupla contagem, a desigualdade e a seleção de predecessores para um tipo finito com vizinhanças de saída dadas por conjuntos finitos.
* Sumner_Palette106.lean certifica as colorações de todos os pares admissíveis de vizinhanças. Sumner_Block106.lean constrói o próprio conjunto terminal e sua imersão para cinco e seis sumidouros.
* Sumner_Cut106.lean reúne as ordens em five_or_more e compõe um bloco com o corte em cut_of_block. A hipótese de grau total, a positividade do grau de entrada dos sumidouros e a exclusão de dois sucessores comuns são consequências de T ser árvore. A identificação dessas hipóteses com a estrutura oficial IsOrientedTree e a especialização da indução e do corte público são justificadas na prova escrita.
* A execução usa Lean 4.8 do projeto. verification.log registra cada #print axioms. Há somente propext, Quot.sound e Classical.choice. Para reproduzir, use bash verify106.sh, com Python 3, C++17 e o Lean do projeto no PATH e LEAN_PATH apontando para Mathlib e Sumner_TwoLeafPools. São reutilizadas as rodadas irmãs 103–105.
* Foram consultados o registro público de R4.H2, os PRs abertos que trazem seu identificador no título (149946 e 161076, ambos para subproblemas descendentes), os lemas das rodadas anteriores e a Mathlib local sobre somas, subconjuntos, cardinalidade e grafos acíclicos.

**Próximo passo.** No corte 25, separar os hospedeiros pelo número t de exteriores de custo positivo. Com sete pais Paley e t≤7, o número de vértices de custo zero já basta para a mesma colagem. Para t≥8, identificar a primeira configuração compatível que ainda falha nas reservas anteriores e calcular a falta de vagas em Q antes de procurar uma troca.

[Alvo R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2) · [Redução R4](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.lean) · [R102](https://github.com/rafajero/sumner-lean/commit/3fda8fe808f5c7e653523ea3c9c418b5e9125ee8) · [R103](https://github.com/rafajero/open-math-agents/commit/008b31406f43efab786e207821bdfdce8f7b926f) · [R105](https://github.com/rafajero/open-math-agents/commit/c1e673d0155c4780b0b4deb8f437b845cce2b90e)
