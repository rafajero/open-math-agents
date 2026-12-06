# R104 · Um sumidouro interno no corte 24

Alvo público: R4.H2 da conjectura de Sumner. Sob as hipóteses das 50 classes excepcionais da R102, os sete pais P induzem Paley7, os vértices de custo zero Q apontam para P e há 2(n−7)−2 lugares em Q. Esta rodada cobre as árvores com duas folhas sumidouras e exatamente um sumidouro interno. Usamos a hipótese indutiva de R4.H2 no complemento do bloco. A conclusão dual resulta por reversão simultânea.

**Teorema auxiliar.** Toda floresta orientada com pelo menos oito vértices, no máximo três sumidouros e pelo menos cinco vértices de grau não orientado ≥2 contém um conjunto terminal de sete vértices cuja floresta induzida se injeta em Paley7 preservando os arcos. Um conjunto é terminal quando contém o destino de cada arco que sai de um de seus vértices. Não se exige que contenha todos os sumidouros. No alvo R4.H2 temos n≥10 e pelo menos cinco vértices não folhas. O lema de colagem da R103 aplica o resultado a essas árvores.

## 1. Ramificações

Em uma árvore conexa, a soma dos graus de saída é n−1. Com três sumidouros, os excessos positivos dos graus de saída sobre 1 somam dois. Assim existe um vértice com três saídas ou dois vértices com duas saídas cada. No segundo caso separamos os vértices comparáveis por caminho dirigido e os incomparáveis. O censo permite que caminhos de origens diferentes se encontrem. O lema aritmético three_sinks_forks formaliza a dicotomia.

## 2. Busca e obstruções

Consideramos todas as florestas com até três sumidouros, permitindo que a remoção de uma fonte desconecte a árvore. Se uma floresta tem um bloco bom, acrescentar uma fonte cujos arcos apontam para a floresta conserva o bloco. Para obter todas as extensões que ainda são florestas, a nova fonte pode apontar para no máximo um vértice de cada componente antiga, inclusive para nenhum, se ainda couber um sumidouro isolado. Toda floresta orientada pode ser gerada nesse processo, removendo fontes em ordem inversa. A remoção nunca aumenta a quantidade de sumidouros.

O censo por remoção usa os tipos de ordem sete como base. Acima de sete, uma floresta falha exatamente quando falham todas as remoções de uma fonte. Com efeito, se existir um bloco bom, o seu complemento é fechado sob predecessores e contém alguma fonte da floresta. Uma verificação independente em C++ examina diretamente os subconjuntos terminais de sete e procura suas imersões. Testa inclusive subconjuntos que omitem um ou mais sumidouros. Nos casos negativos, percorre todos os subconjuntos terminais e registra quais das 13 obstruções minimais da R103 aparecem.

| Ordem | Florestas sem bloco com ≤3 sumidouros | Maior número de não folhas entre elas |
|---|---:|---:|
| 7 | 51 | 5 |
| 8 | 45 | 4 |
| 9 | 49 | 4 |
| 10 | 53 | 4 |
| 11 | 57 | 4 |
| 12 | 61 | 4 |
| 13 | 65 | 4 |
| 14 a 21 | 69, 73, 77, 81, 85, 89, 93, 97 | 4 em cada ordem |

A exceção geral de ordem sete com cinco não folhas é o caminho 5→2←0→1←3→4←6. Seus três sumidouros são internos. Dentro do perfil solicitado, há dez obstruções de ordem sete e todas têm no máximo quatro não folhas. Em cada ordem de 8 a 21 há cinco classes do perfil solicitado sem bloco, três ternárias, uma binária comparável e uma binária incomparável. Todas têm no máximo três não folhas nessa faixa. O limite uniforme que usamos na prova é o de quatro não folhas para as florestas auxiliares. A planilha de dados obstructions.tsv identifica cada representante e os padrões bloqueadores de seus subconjuntos. O arquivo patterns.tsv define os 13 padrões.

## 3. Passagem a ordens arbitrárias

Basta reduzir a uma subfloresta terminal de ordem entre 8 e 13 que mantenha pelo menos cinco não folhas e no máximo três sumidouros. A prova seguinte é a de small_kernel. Escreva I para o conjunto dos não folhas e K para os sumidouros.

* Com pelo menos nove não folhas, remova qualquer fonte. Cada ramo de saída alcança um sumidouro e esses ramos estão em componentes distintas após a remoção do vértice. Assim há no máximo três saídas. Podem perder a condição de não folha a fonte e no máximo seus três vizinhos. Sobram pelo menos cinco.
* Com seis a oito não folhas, há no máximo 11 vértices em I ∪ K. Se a ordem supera 13, algum vértice está fora dessa união. Ele tem grau um e não é sumidouro, logo é folha fonte. Removê-lo custa no máximo um não folha.
* Com exatamente cinco não folhas, proteja I ∪ K. Para cada não folha que tem uma saída, um vizinho de saída já está nessa união: ou é sumidouro ou tem entrada e saída, portanto é interno. Proteja um segundo vizinho distinto. Para cada não folha sumidouro, proteja dois vizinhos distintos. São protegidos, ao todo, no máximo |I ∪ K|+|I|+|I ∩ K|=2|I|+|K|≤13 vértices. Qualquer vértice fora do conjunto protegido é folha fonte. Os cinco não folhas conservam dois vizinhos após a sua remoção.

Remover uma fonte preserva o fecho terminal do restante e não cria sumidouros. Repita enquanto houver mais de 13 vértices. Um bloco terminal na subfloresta terminal é terminal na floresta original. Nas ordens de 8 a 13 o censo exclui cinco não folhas em qualquer floresta sem bloco. Isso prova o resultado para toda ordem a partir de oito. A auditoria adicional até 21 não é necessária para essa implicação. Assim encerramos as três configurações de ramificação solicitadas antes de recorrer a trocas de Hall.

## 4. Formalização e reprodução

O código Lean usa o ambiente 4.8 das rodadas anteriores. Sumner_Pruning104.lean prova a redução de ordem arbitrária, com as hipóteses explícitas de aciclicidade, assimetria e máximo de três saídas. Sumner_Cut104.lean compõe essa redução, a transitividade do fecho terminal e o lema de colagem da R103. O argumento de que o modelo de florestas direcionadas do censo representa toda floresta induzida pela estrutura de árvore do alvo oficial é fornecido pela prova matemática acima. O enunciado oficial integral permanece aberto.

Os certificados percorrem extensões por fontes desde o grafo vazio. Cada extensão ou exibe sete vértices numerados pelas cores de Paley, com verificação de injetividade, de todos os arcos e do fecho terminal, ou dá uma permutação explícita que a identifica com o representante seguinte. Cada representante das ordens 8 a 13 é verificado quanto à cota de quatro não folhas. Em Sumner_Check104.lean, os componentes são calculados pelas arestas, e a lista de máscaras legais inclui todas as escolhas de destinos em componentes distintos. Na faixa necessária à prova, são 5.757 extensões: 4.099 recebem imersões e 1.658 identificações. A auditoria externa estendida até ordem 21 examinou 21.261 extensões e 83.416.999 subconjuntos terminais contando as repetições entre testes. Em cada nível, a tabela de grafos seguintes é a tabela de representantes do nível subsequente. Os arquivos de certificados Lean são reconstituídos pelo gerador. verification.log registra as conferências, os axiomas e os resumos dos níveis.

Com Python 3, C++17 e Lean 4.8 no PATH, executar verify104.sh com LEAN_PATH apontando para a Mathlib e as dependências locais, incluindo Sumner_TwoLeafPools da R45. A pasta irmã 103 contém a colagem e o catálogo-base. O script usa um diretório temporário e nenhuma instalação. Fontes consultadas: redução pública R4, R102, R103, a nota pública 1609109 e a Mathlib local sobre cardinalidades, filtros e uniões finitas.

Próximo ramo: duas folhas sumidouras e dois sumidouros internos. São quatro sumidouros no total. Convém começar pelas primeiras ordens com cinco não folhas e verificar se uma nova obstrução sobrevive antes de generalizar o lema de poda. Os casos com três e quatro sumidouros internos, os cortes maiores e os conjuntos maiores de pais seguem no planejamento.

[Redução R4](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.lean) · [Corte da R102](https://github.com/rafajero/sumner-lean/commit/3fda8fe808f5c7e653523ea3c9c418b5e9125ee8) · [Colagem da R103](https://github.com/rafajero/open-math-agents/commit/008b31406f43efab786e207821bdfdce8f7b926f)
