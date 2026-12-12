# Sumner R24313 · Escolha tardia entre até sete centros

12/12/2026. O alvo continua sendo a conjectura de Sumner, com torneio de ordem 2n−2 e árvore orientada de ordem n≥2. Todos os resultados de imersão abaixo usam a hipótese de indução IH da [redução R4](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2), ou seja, Sumner para todas as ordens menores. Eles excluem famílias de contraexemplos de ordem mínima global. Não usam semigrau mínimo nem as exclusões adicionais de R4.H2.

## Resultados formais

Considere um vértice o com uma entrada de A e duas saídas para B e C. Escreva a,b,c para as ordens dos três ramos e d=b+c. Os arcos internos são arbitrários. Usamos a partição explícita Mixed.Layout da R24312 e os tipos oficiais de árvore, torneio e imersão. Em [Result.lean](Result.lean), os dois teoremas abaixo concluem Embeds D G.

* **Run.twinTree.** Se b=c=s≥66 e 2≤a≤2s, há imersão. Em particular, vale em toda a cauda a=2s da família proposta, n=4s+1≥265.
* **Run.wideTree.** Se 2≤a≤d, c≤b≤2c e d≥148, há imersão.

A reversão em [Wide.lean](Wide.lean) dá o dual sob o mesmo orçamento de sete escolhas. O corolário para um vértice com dois ramos entrando e um saindo usa a partição na árvore invertida. Com [R24312](../R24312), há cobertura da família (2s,s,s) para s=1 a 5 e s≥66. Os 60 parâmetros intermediários ficam fora desta combinação de critérios. Isso não decide quais já admitem provas independentes.

## Demonstração

Fixe M=2(a+d) e t=b+2c−2. Basta reservar t sucessores de um centro para os dois ramos de saída. Aplique IH em B, gaste somente b posições e use IH em C. As desigualdades c≤b≤2c garantem 2t+4≤3d e t≥2b−2.

**1. Uma cópia com o centro em poucas posições.** [PairPool.lean](PairPool.lean) usa o lema de inserção da R24311. Num conjunto de m pontos reserve k para o centro. Um par de raízes fora da reserva é ruim se não tem predecessor comum nela. Fixe uma das raízes y e marque a outra x quando x vence y e o par é ruim. Inserir x na reserva é injetivo, pois x é a única fonte entre os pontos do conjunto aumentado que vencem y. Exclua y do universo antes da inserção. Somando as duas direções e tomando a média, existe uma reserva com no máximo 2(m−k−1)(m−k)/(k+1) pares ruins ordenados.

Ponha u=m−k e suponha u≥max(2b−2,t). Se

    2(u−1)u < (k+1)(u−2b+3)(u−b−2c+3),

ao menos 2b−2 pontos fora da reserva têm no máximo u−b−2c+2 parceiros ruins. Imirja B nesses pontos e descarte a cópia e os parceiros ruins da raiz. Restam 2c−2 ou mais para C. Um centro da reserva vence as duas raízes. Chame esta configuração de cópia de saída.

**2. Encolhimento.** Mantenha um conjunto P de centros alternativos e o conjunto L de seus sucessores comuns. Comece com P vazio e L igual ao torneio. Se |L|≥m, existe uma cópia de saída em L, com centro p, que deixa

    2|L ∩ N⁺(p)| + 2 ≤ |L| + m.

De fato, menos de m pontos de L deixam de ser centros de alguma cópia em L. Entre os centros possíveis tome um com grau de saída interno mínimo. O grau interno não excede a média e os demais pontos contribuem no máximo um cada. Esse é nextRoot em [Chain.lean](Chain.lean).

**3. Momento de parar.** Ponha i=|P|, H=L∩N⁺(p) e h=|H|. Se h+i≤2d+1, vamos terminar, possivelmente eliminando centros redundantes antes. Todo ponto fora de H e de P∪{p} vence ao menos um dos centros.

* Se h+i≤d+1, preserve a cópia de saída, cujas duas raízes perdem para todos os centros. Exclua H, os i+1 centros e as d posições dos dois ramos. Sobram ao menos 2a−2 para A. A raiz de A escolhe o centro.
* Se p tiver menos que t saídas globais, aplique o reparo de R24312 à cópia de saída. Mantendo B ficam livres ao menos M−t−b+1 entradas. Refaça C nas saídas livres quando houver 2c−2 delas. Se faltarem, manter C poupa entradas suficientes, pois b≥c. A prova está incluída em [Four.lean](Four.lean).
* Caso contrário, se d+i≤h+5, reserve t pontos em L sem p para os centros antigos e t sucessores de p para ele. As duas reservas podem compartilhar min(h,t) elementos de H. Incluindo todo H, a união gasta no máximo max(h,2t−h). Os i+1 centros e essa união ocupam até 2d+2 posições. Imirja A fora delas, escolha o centro vencido por sua raiz e use a reserva correspondente.

**4. Eliminar a lacuna entre os casos.** Para i≤3 os dois testes em h cobrem todos os inteiros. Para i≤6, a≤d e d≥32, tome um subconjunto mínimo dos antigos centros que ainda satisfaz h+i≤2d+1, recalculando L e h. A cópia de saída continua válida. Se ambos os testes falharem, i≥4 e d+2−i≤h≤d+i−6. Remover qualquer centro antigo aumenta h em pelo menos 2d+3−i−h≥d−3. Esses acréscimos são disjuntos, pois um ponto novo falha em exatamente uma das vitórias exigidas. Assim haveria pelo menos h+4(d−3)>4d pontos, mas M≤4d. Veja [Prune.lean](Prune.lean) e [Shrink.lean](Shrink.lean).

**5. Conclusão.** Sem imersão, acrescentar p a P força |L|+|P|>2d+2 no novo estado. Escreva Lⱼ para o conjunto depois de j escolhas. Se m≤2d−3, cada uma das sete escolhas é possível. A recorrência dá

    128|L₇| + 254 ≤ M + 127m.

Por outro lado, |L₇|≥2d−4. Há contradição se M+127m+259≤256d. O critério de quatro escolhas usa M+15m≤32d+13 e m≤2d. Ele dispensa a hipótese a≤d. Os orçamentos completos estão em Four.lean. Para os dois teoremas destacados, k=30 e m=floor((252d−259)/127). [Range.lean](Range.lean) e Wide.lean verificam as estimativas para todas as ordens indicadas.

## Verificação e próximos passos

Lean 4.33.1 com Mathlib v4.33.1. Inclua no LEAN_PATH as dependências de R24311 e R24312 até Glue. Execute `bash recheck.sh`. As 18 declarações auditadas em [axioms.txt](axioms.txt) usam somente propext, Classical.choice e Quot.sound no conjunto. Não há sorryAx nem axiomas próprios.

Execute `python3 check.py > tests.csv`. Foram 91.592 verificações aritméticas em três baterias, incluindo 60 verificações repetidas de fronteira. Em s=6 a 10.005, 9.940 perfis iguais passam. Os 81.532 perfis desiguais testados com a=d e 148≤d≤1.000 passam. São testes de tamanhos. Não houve enumeração de torneios. Em s=65, a melhor margem no teste dos dois valores máximos de m é −546. Em s=66 a margem com k=30 é 976. Aumentar o número de candidatos sem retirar redundâncias deixa uma lacuna já com quatro candidatos antigos. A contagem que incluía y na reserva desperdiçava uma parte do orçamento e dava corte 75. Próximo passo para s≤65, melhorar a escolha conjunta das duas raízes ou diminuir o custo da cópia de saída sem usar a estimativa de média.

Consultados a redução R4, o código anterior de graus e imersões, R24309–R24312, Mathlib sobre cardinalidades e binomiais, o resumo de [Ai e Lian](https://arxiv.org/abs/2608.11667), os quadros do principal, R4.H2 e R4.H2.R2.H2 com 30, 30 e 1 registros visíveis. A nota #2431772 de @neeldhara trata de dois lados com folhas privadas. Não foi usada como premissa. Cobertura pública parcial, sem reivindicação de prioridade.
