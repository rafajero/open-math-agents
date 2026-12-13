# Sumner R24320 · Cadeias de candidatos a pai terminal

12/12/2026. Resultado parcial para [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2). Usamos Sumner em ordens menores, árvore orientada D de ordem n em torneio G de ordem 2n−2. Na direção com um vértice de saída quatro, valem as exclusões residuais da R24269 (sem coração de quatro, sem absorção de sumidouros, núcleo de pelo menos cinco vértices, n≥7). Por reversão simultânea interpreta-se a direção oposta.

## Resultado

[sharpResidual](Sharp20.lean) diz que, se falhar a imersão, existe pai terminal e cada pai terminal p com k sucessores, todos folhas sumidouro, tem pelo menos dois predecessores ou satisfaz n≥88 e

    n ≥ 2^(i−1) (k+16−3i) + k−13    para 3 ≤ i e 3i ≤ k+13.

A forma Lean usa a desigualdade duplicada. A R24269 já força k≥5 e pelo menos um predecessor. Tome i=⌊(k+13)/3⌋. O coeficiente k+16−3i está entre 3 e 5. A cota cresce exponencialmente em k. Para k=5,6,7,8,9 os mínimos necessários são 88,121,154,187,252. A cota linear anterior, 3k+11 de SingleAllOrders, dava 26,29,32,35,38. São limites necessários nesse caso. Os exemplos numéricos não afirmam existência de contraexemplos.

## Prova

1. Suponha que p tenha um único predecessor. Retire p e suas k folhas. Restam n−k−1 vértices. Para qualquer reserva Z de até 2k+2 posições, a hipótese indutiva encaixa o restante fora de Z. Se todo vértice externo vence algum q de Z com k vitórias internas, ponha p em um desses q vencidos pela imagem do predecessor e use as vitórias para as folhas. Assim uma falha implica [Blocked](FanPool20.lean).
2. Sejam P os i candidatos já escolhidos, L seus sucessores comuns e x em L com pelo menos k vitórias globais. Ponha h igual ao número de vitórias de x em L. Se |L|≥k+1 e h≥i−2, então h+i≥2k+2. De fato, pelo lema pools da R24318, uma reserva auxiliar J contém os h sucessores comuns novos, k vitórias de x e pelo menos k−1 membros de L sem x, com tamanho até max(h,2k−1−h). Se h+i≤2k+1, a união de P, x e J custa até 2k+2. Cada candidato antigo vence x e os k−1 membros. Todo vértice externo vence um candidato porque os sucessores comuns ficaram dentro. Contradição.
3. Comece com um x arbitrário de grau d≥k tomando P vazio no passo 2. Após a primeira escolha, L₁ tem tamanho d. Para i candidatos, exclua de Lᵢ os vértices de grau global abaixo de k (até k−3 por GreedyAbsorption) e os de grau local abaixo de i−2 (até max(0,2i−5) por contagem de arcos). Enquanto 3i<k+11, o limite |Lᵢ|+i≥2k+3 garante que sobrou alguém. Escolha um vértice de grau mínimo entre os restantes. A média nesse subtorneio dá [advance](Select20.lean)

       2|Lᵢ₊₁| + 4 ≤ |Lᵢ| + k + max(0,2i−5).

4. Para i≥3, a quantidade 2^i (|Lᵢ|+13−k−2i) não cresce. Os passos 1 e 2 da recorrência dão a cota superior 2d+32−2k. O limite inferior de |Lᵢ| dá [gapScore](Seed20.lean), ou seja, 2^i (k+16−3i)+2k ≤ 2d+32. Pela faixa média anterior existe d≥k com d≤n−3. Substitua e obtenha orderGap. O índice 5 já implica n≥88.

## Escopo e reprodução

A redução deixa abertos os pais com vários predecessores e as ordens acima da cota. Com dois predecessores, vitórias individuais em Z podem apontar para candidatos distintos. [check.py](check.py) verifica essa obstrução em 32 torneios de semigrau mínimo quatro com graus de saída iguais a quatro ou pelo menos 2k+4. Isso refuta apenas a inferência para uma reserva fixa. A próxima tentativa deve escolher a imagem de uma componente condicionada à primeira, ou construir uma reserva comum. O corte da R24319 que exige sumidouro interno tem alcance limitado na direção em que todos os sumidouros já são folhas.

Lean 4.33.1, LEAN_PATH com dependências anteriores incluindo Step8, SingleAllOrders e FrontOneResidual. Executar bash recheck.sh e python3 check.py > tests.csv. [Nove auditorias](axioms.txt) nos quatro módulos. 256 verificações aritméticas e 32 obstruções locais. Consultados R4, R24236, R24269, R24313, R24318–19, Mathlib local e quadros principal, R4.H2 e R4.H2.R2.H2 com cobertura parcial. Nenhuma premissa externa nova.
