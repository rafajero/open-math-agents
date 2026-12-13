# Sumner R24321 · Dois predecessores e escolha da segunda componente

12/12/2026. Resultado parcial de [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2). Assumimos Sumner em ordens menores para uma árvore orientada D de ordem n e torneio G de ordem 2n−2.

## Resultado

Considere a direção residual com vértice de saída quatro, n≥7, sem coração de quatro, sem absorção de sumidouros e núcleo de pelo menos cinco vértices. Se um pai terminal p tem dois predecessores, retire p e seus k sucessores, todos folhas sumidouro. A floresta restante tem duas componentes A e B, com b=|B|≤|A|. Usamos a partição de DoubleExtra da R24238.

[residualPair](Front21.lean) prova que uma falha de imersão exige k≥5 e, para cada inteiro i≥3 com 3(i+s)≤k+13,

    t = max(0, 2b−3)
    s = max(0, t(t+1)/2−2b)
    n ≥ 2^(i−1) (k+16−3(i+s)) + k + 2s − 12.

A forma Lean duplica a desigualdade. Para b=1,2,3 temos s=0 e n≥89. Para k=5,6,7,8 os mínimos necessários nessa faixa são 89,122,155,188. Para b=4 e k=35, i=9 exige n≥805. Para b=5 e k=80, i=13 exige n≥12392. O limite é exponencial em k com b fixo. Se k+13<3(3+s), nenhum índice é admissível e a fórmula não exclui ordens. Em particular, b=4 e k=5 permanecem fora dessa estimativa.

[pairGap](Pair21.lean) vale para qualquer partição indicada, com |A|≥2, k≥5 e exclusão de absorção de sumidouros. A versão splitGap permite r≥2 predecessores se apenas um está em A e os demais em B. Substitua −12 por r−14. Não é necessário que B seja conexo.

## Argumento

1. Aplique a faixa média da R24269 para escolher x de grau de saída d entre k e n−2−r. Há pelo menos |A|+max(1,2b−2) vitórias sobre x, pois a condição sobre i implica b≤k+4. A reserva Z contém x. Os candidatos seguintes são vencidos por x.
2. Para cada candidato y em Z vencido por x, faltam no máximo t posições de entrada além de x para receber B. [protect](Support21.lean) completa as posições em conjunto. Para cada vértice deficitário, adicione os predecessores externos necessários ou todos os disponíveis, se faltarem. Com l deficitários, os arcos entre eles já pagam l(l−1)/2 posições. O total extra é no máximo lt−l(l−1)/2≤t(t+1)/2. Se todos os predecessores ficaram protegidos, nenhum vértice externo pode escolher y.
3. Se |Z|+s≤2k+2, a reserva ampliada custa no máximo 2k+2+2b. Encaixe A fora dela por indução. Se a imagem do predecessor de A vence algum candidato c com k vitórias em Z, coloque p em c. Para c=x, use o grau global de entrada descontando a imagem de A. Para outro c use a reserva ampliada. Encaixe B nos predecessores livres de c por indução. Os k filhos ficam nos sucessores reservados, automaticamente separados. [deferPart e transfer](Defer21.lean) usam SplitRestore. A obstrução da R24320 a escolher os dois predecessores independentemente é evitada.
4. [Chain21](Chain21.lean) adapta a cadeia da R24320 mantendo x e seus sucessores. Com j candidatos e L seus sucessores comuns, uma falha força |L|+j+s≥2k+3. Ao acrescentar um novo candidato, o grau local mínimo admitido passa a max(0,j+s−2). A seleção por média dá 2|L'|+4≤|L|+k+max(0,2(j+s)−5). Iterando desde d obtemos 2^i(k+16−3(i+s))+2k+4s≤2d+32. Substitua a cota superior de d.

## Verificação e limite

Lean 4.33.1, com os módulos anteriores no LEAN_PATH incluindo Sharp20, SplitRestore e DoubleExtra. Executar bash recheck.sh e python3 check.py > tests.csv. [Dez auditorias](axioms.txt), quatro hipóteses de trabalho, 5.227 testes agrupados em 4.096 limites, 32 custos e 1.099 torneios rotulados de até cinco vértices. Cada torneio testa seis valores de t. O teste de custo avalia a estimativa triangular. A insuficiência do orçamento a partir de b=4 não refuta outra construção.

Consultados R24232, R24238, R24249, R24269, R24320, Mathlib local e quadros principal, R4.H2 e R4.H2.R2.H2, com cobertura parcial. Próxima tentativa para b=4 e k pequeno consiste em aproveitar predecessores externos compartilhados ou garantir por grau global um segundo candidato. Para b=4 a estimativa custa 15 posições e o orçamento adicional é 8.
