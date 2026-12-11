# Reserva externa para árvores de três níveis

## Alcance

Prova escrita sob as hipóteses indutivas de R24272, com pivô de grau de saída quatro e exclusão de absorção de sumidouros. A seleção simultânea dos vértices está compilada em OutsideRoom.lean. A decomposição da árvore e a montagem a seguir são informais.

Tome um centro h com k ≥ 4 grupos. Cada grupo tem três satélites, cada satélite tem três centros finais. Substitua toda ligação entre dois centros por uma fonte que aponta para ambos. Acrescente cinco folhas-sumidouro a cada centro. Há 13k+1 centros, 13k fontes e j=65k+5 folhas, logo n=91k+6. A contagem de vértices internos supera cinco. Em particular, k=4 dá a árvore de check_depth.py.

## Prova

Suponha que a árvore não se imerja. Use o lema forced_pair_with_scores com h e o primeiro grupo. Produz x,y distintos com pelo menos n−1 predecessores comuns e graus de saída de pelo menos 12 e 6, respectivamente. Fixe U de exatamente n−1 nesses predecessores. Nenhum dos dois centros tem saída para U. Reserve x,y e dez folhas fora de U. De fato, y tem cinco saídas distintas de x e então x ainda tem pelo menos seis saídas distintas de y e das cinco escolhidas. Essas doze posições ficam intocadas.

Pelo lema many_with_outside_room, sob não absorção, se 2g ≤ j+2 e 2(|U|+e) ≤ 3j+1, mais de |U|−j vértices de U têm simultaneamente grau global maior que g e mais que e saídas fora de U. O argumento separa, entre j vértices ruins, os de grau global baixo e limita as saídas dos demais descontando os arcos internos contados uma única vez. A soma contradiria R24269. Com g=114 e e=25, branch_pool garante pelo menos 26k+1 candidatos.

Após retirar os dois centros e suas folhas, restam k−1 braços de 91, três de 28 e uma fonte isolada. Em um dos braços de 91 adie as 65 folhas. O núcleo induzido tem 26 vértices. A hipótese de indução para florestas coloca-o nos candidatos, pois 2·26−2 ≤ 26k+1. Reponha primeiro 14 folhas fora de U. Em cada escolha, há pelo menos 26 saídas externas para o pai e no máximo 12+13 impedimentos externos. Reponha as outras 51 onde couberem. Cada pai tem pelo menos 115 saídas globais e há no máximo 12+26+64=102 posições ocupadas antes da última escolha.

Esse braço utilizou no máximo 77 posições de U. Restam pelo menos 91k−72 posições para k−2 braços de 91, três de 28 e uma fonte isolada, num total de 91k−97 vértices. A folga de 25, mais os 85 vértices posteriores aos braços de 91, cobre a demanda adicional 89. Para o último braço de 28, a folga e o vértice isolado dão exatamente 26 posições adicionais. A fonte final cabe no espaço restante. Aplique o empacotamento ordenado por indução. Toda ligação aos dois centros reservados sai de uma fonte em U, inclusive no primeiro braço, pois só folhas foram deslocadas para fora. Isso completa uma imersão, contradição.

## Limite

A comparação finita com os cortes anteriores diz respeito a k=4. O argumento com reserva externa vale para todo k ≥ 4. Generalizá-lo requer garantir pais com vagas simultâneas quando j é menor ou quando os braços não possuem folhas suficientes para pagar a folga.
