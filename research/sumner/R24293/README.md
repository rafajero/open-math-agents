# R24293 · Centros adjacentes

O primeiro item está resolvido sob a indução oficial de [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2) quando todas as ligações são diretas. Se há também ligações de comprimento pelo menos três, a solução é parcial. Os outros dois itens do plano e R4.H2 geral permanecem abertos.

## Caso direto em Lean

Seja D uma árvore orientada de ordem n. Selecione k folhas-sumidouro, com 0<k<n. O núcleo retido tem c=n−k vértices e h deles são pais de pelo menos uma folha selecionada. Se c≤h+1, a conclusão de Sumner segue da hipótese de Sumner para ordens menores. Em particular, qualquer árvore de centros ligados diretamente, com uma ou mais folhas-sumidouro próprias por centro, satisfaz essa condição. As orientações internas e quantidades de folhas são arbitrárias. A reversão simultânea dá o dual em prova escrita.

O teorema [embeds_adjacent_centers](Adjacent.lean) usa exatamente a hipótese de indução do projeto e um LeafPlan com os arcos das folhas, sem exigir semigrau especial. O resultado mais geral embeds_of_short_core dispensa a indução se for possível imergir o núcleo em todo subconjunto de c+h−1 posições do torneio considerado.

**Prova.** Construa um conjunto U de c+h−1 posições escolhendo, a cada passo, um vértice de grau de saída máximo no torneio restante. Ele vence pelo menos metade dos outros vértices restantes. Quando c≤h+1, temos c+h−1≥2c−2. A indução em ordens menores e o lema do projeto para florestas dão uma cópia do núcleo em U, incluindo o caso unitário. Denote sua imagem por C.

Para um conjunto não vazio P de p imagens de pais, considere o último x escolhido em P. Das posições posteriores, pelo menos 2n−2−|U| estão fora de C e no máximo c−p estão em C. Assim o número b de saídas de x fora de C satisfaz

    2b ≥ 2n−2−(c+h−1)−(c−p) = 2k−h+p−1.

Os h−p pais omitidos excluem pelo menos h−p folhas da demanda. Como b é inteiro e h≥p, b≥k−(h−p). Logo as saídas disponíveis já cobrem a demanda de qualquer conjunto de folhas com esses pais. Aplicando Hall obtemos imagens distintas para todas as folhas. A escolha gulosa está em [GreedyPool.lean](GreedyPool.lean) e a extensão em [PrefixHall.lean](PrefixHall.lean).

## Misturas com ligações longas

Mantemos uma ou mais folhas-sumidouro por centro e ligações de uma ou de pelo menos três arestas. Não há limite de ordem.

* Se existe um ponto comum aos lados das caudas de todas as ligações diretas, tome ali a raiz e avance até uma fonte por arcos percorridos ao contrário. Nenhum desses passos sai de um lado escolhido, pois sua única aresta de saída para o outro lado aponta para fora. Todas as ligações diretas ficam orientadas de pai para filho. A contagem de R24292 aplica-se às componentes de entrada restantes, nas quais somente ligações longas podem conectar ramificações. Isto cobre qualquer ligação direta isolada, sem hipótese indutiva.
* Mais geralmente, sejam A as ligações diretas e D₀ as diretas orientadas do filho ao pai. Se 2D₀≤A e nenhuma liga diretamente duas ramificações de uma componente de entrada, a conta de R24292 ainda basta. Um braço curto iniciado em centro gasta ao menos uma ligação direta, assim como cada ocorrência cobrada de distância dois entre ramificações. Os segmentos envolvidos são disjuntos em arestas. Os demais braços curtos iniciam em internos ativos e usam ligações longas distintas. A soma segue por [MixedBudget.lean](MixedBudget.lean).
* Para filhas ramificadas adjacentes, [Argument.md](Argument.md) fornece uma recorrência que reserva subárvores inteiras nas entradas. A cota pode ser excessiva. Alternativamente, execute a construção da R24289 no próprio núcleo, em qualquer orientação global. Com a pais ativos e custo E já descontada a partilha de R24290, bastam 2c+2E−a−1 posições. Se c−h+2E≤a, aplica-se embeds_of_short_core.

Os argumentos combinatórios para casos mistos são provas escritas. Só as contas auxiliares de MixedBudget e os teoremas gerais acima estão compilados. Não se reivindica prioridade bibliográfica.

## Verificação reproduzível

Lean 4.33.1, quatro fontes e 12 declarações auditadas por #print axioms. Foram reutilizados FanReservoir, ParentWindow, a redução oficial R4, o lema de imersão de florestas e Hall de Mathlib. Os logs estão junto às fontes.

Os testes são estruturais, com multiplicidade. Em cada perfil usamos uma folha-sumidouro por centro. Não há enumeração de torneios. No script profiles.py a posição j tem pai de índice menor que j. Os códigos 0 e 1 dão as duas orientações da ligação direta. Os códigos 2 a 9 codificam pelos bits de código menos dois o sentido das três arestas a partir do pai. Para reproduzir, execute profiles.py e separe as primeiras 246200 linhas em profiles.jsonl e as 12000 restantes em sample.jsonl. Depois grave as saídas de refine.py e core.py em refined.jsonl e core.jsonl respectivamente e rode star.py.

* 246.200 perfis de três a cinco centros, dos quais 144.256 mistos. Todos passaram pelo critério aplicável, incluindo a indução para os puramente diretos.
* 12.000 perfis adicionais de seis a 24 centros. A primeira triagem deixou 995 mistos. A partilha e a recorrência recuperaram 412. A cota do núcleo recuperou outros 203.
* Os 380 restantes eram estrelas. Com uma folha por centro, cada braço direto tem ordem dois e cada braço longo da amostra tem ordem quatro. Os cálculos de [R24284](../R24284/README.md) verificam orçamentos positivos de entrada e saída com soma no máximo n. A forte conexidade de R4.H2 e a indução bastam para esses perfis. Esta última verificação não afirma cobertura para multiplicidades arbitrárias de folhas.

Os 1.958 reexames de perfis anteriores estão separados dos 258.200 perfis iniciais. Para completar o item misto, priorizar uma imersão do núcleo em c+h−1 posições ou uma prova que permita colocar apenas a raiz da filha adjacente nas entradas do pai.
