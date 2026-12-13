# Sumner R24322 · Vários candidatos iniciais

13/12/2026. Resultado parcial para [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2). Assuma a conjectura para ordens menores, árvore orientada D de ordem n e torneio G de ordem 2n−2.

## Resultado

Na direção com vértice de saída quatro, n≥7, sem coração de quatro, sem absorção de sumidouros e núcleo de pelo menos cinco vértices, considere um pai terminal com dois predecessores e k filhos que são folhas sumidouro. Retire o pai e seus filhos. Denote por b o tamanho do menor dos dois ramos restantes.

[frontPair](Front22.lean) e [pairBound](Front22.lean) implicam que uma falha exige k≥5 e, quando 2≤b e 2b≤k+6, para cada inteiro i≥5 com 3i≤k+19,

    n ≥ 2^i (k+22−3i) + k − 96.

Em particular i=8 exige n≥677 para toda essa faixa. Tomando i=⌊(k+19)/3⌋, os mínimos necessários para k=5,6,7,8 são 677,934,1191,1448. Para k=5, b=4 ou 5 a fórmula da R24321 não tinha índice admissível. Para b=2 ou 3 ela exigia n≥89. O caso b=1 conserva o resultado anterior. Ficam em aberto as ordens acima da cota e os perfis não alcançados. Estes mínimos são condições necessárias do argumento, sem afirmação de existência de contraexemplos.

[multiGap](Apply22.lean) permite r≥2 entradas quando a parte A de tamanho a≥2 tem apenas uma delas, e B de tamanho b tem todas as demais. Exige uma partição da floresta podada sem arestas entre as partes, k≥5, 2≤b, 2b≤k+6 e a exclusão de absorção de sumidouros. A conclusão substitui −96 por r−98. Não se exige que B seja conexo.

## Prova

1. Ponha m=2b−2. Podemos reservar 2k+4+m vértices e encaixar A fora da reserva. Se a imagem da entrada de A vence um candidato com k vitórias reservadas e m entradas reservadas ou a+m entradas globais, encaixe B nas entradas livres e os filhos nas vitórias. É o lema deferPart da [R24321](../R24321/Defer21.lean).
2. Escolha m candidatos iniciais S entre os pelo menos k+4 vértices com grau de saída entre k e n−2−r garantidos por MediumScoreBound. Cada um tem a+m entradas globais. Seja L(P) o conjunto de sucessores comuns de P. Para qualquer subconjunto P de S, [initial](Base22.lean) força |L(P)|+|P|≥2k+5+m. Ao acrescentar um candidato, use duas reservas de k vitórias, uma comum aos antigos e outra para o novo, cobrindo a interseção de tamanho h. Run.twoPools limita o custo a max(h,2k−h). Se a desigualdade falhar, todo vértice externo vence algum candidato apto e o passo 1 conclui.
3. Todo novo candidato escolhido em L(P) já tem as m entradas dos iniciais. Esse é o ganho que dispensa o custo triangular da R24321. Após j acréscimos escreva Lⱼ para o conjunto comum. Em [keepLarge](Step22.lean) o novo candidato também fornece uma vitória aos antigos. Leaves.pools dá custo até max(h,2k−1−h). Para h≥j−4 a falha exige |Lⱼ₊₁|+j+1≥2k+5.
4. Exclua até k−3 vértices de grau global abaixo de k e até max(0,2j−9) de grau local abaixo de j−4. Enquanto 3j<k+17, resta alguém. Escolher grau mínimo no conjunto restante dá 2|Lⱼ₊₁|+4≤|Lⱼ|+k+max(0,2j−9). A partir de j=5, a quantidade 2^j (|Lⱼ|+17−k−2j) não cresce. Os cinco primeiros passos limitam essa quantidade por |L₀|+100−k. Use |Lᵢ|≥2k+5−i e |L₀|≤n−2−r para obter a fórmula. Ver [commonGap](Power22.lean).

## Auditoria e continuidade

Lean 4.33.1 com dependências até Front21 no LEAN_PATH, incluindo os pacotes da Mathlib antes do diretório principal. Executar bash recheck.sh e python3 check.py > tests.csv. [Nove auditorias](axioms.txt) usam apenas axiomas padrão. 103.636 testes aritméticos, incluindo 256 ordens mínimas, 17.664 verificações da quantidade de candidatos e 85.716 orçamentos. As 256 primeiras larguras fora da faixa falham por insuficiência da garantia de candidatos. Para b=6 e k=5 são precisos dez e a cota garante nove. Investigar um candidato adicional com suporte separado.

Consultados R24225, R24238, R24269, R24313, R24318, R24320–21, Mathlib local e quadros principal, R4.H2 e R4.H2.R2.H2, com histórico parcial. Sem premissa externa nova.
