# Sumner R24315 · Fechamento de 6 a 38 para dois ramos iguais

12/12/2026. **Resultado parcial sob indução.** Seja D uma árvore orientada de ordem n com um vértice o de grau três, uma entrada de um ramo A de tamanho a e duas saídas para ramos B e C de tamanho s cada. Admita qualquer orientação interna. Sob Sumner para todas as ordens menores, se 2≤a≤2s, D se imerge em todo torneio de ordem 2n−2. A inversão de todos os arcos dá o dual. Em particular, vale para (2s,s,s) para todo s≥1. A hipótese é a indução de [R4](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2). Não há condição de semigrau. Isto exclui tais configurações em contraexemplos de ordem mínima global.

**Estado da prova.** A demonstração abaixo é escrita, com lemas formalizados em Lean 4.33.1. Para s≤5 use o orçamento de [R24312](../R24312/Repair.lean), inclusive s=1 pelo máximo com 1. Para s≥39 use [R24314](../R24314/Flex.lean). Nesta rodada, [Result.lean](Result.lean) prova diretamente a partir de 35 e trata um caso de retirada em toda a faixa. [Finish.lean](Finish.lean) reduz os 33 tamanhos a uma propriedade local precisa. Permanecem escritas a classificação estrutural dos ramos, a construção geral da ordem e do percurso na arborescência e a composição desses casos para fornecer a hipótese late. Não há aqui uma formalização integral do novo teorema nem da conjectura.

## 1. O que é preciso fazer dentro de um conjunto U

Escreva d=2s, M=2(a+d), t=3s−2. As imagens do centro que já consideramos formam um conjunto P. Seja L o conjunto de sucessores comuns de P no torneio S, com L=S se P for vazio. Temos P∩L vazio. Denote por v,w as raízes de B,C ligadas a o. Uma cópia de saída consiste nas imagens disjuntas de B e C e numa posição livre para o que vence as imagens das duas raízes.

Com pelo menos três e no máximo cinco pontos em P, tome U⊆L de tamanho

* m=4s−2 para 6≤s≤11,
* m=4s−4 para 12≤s≤38.

Queremos p em U e um conjunto F de até d−2 pontos, fixado antes da escolha de q, tais que **para todo q em P∪{p}** haja uma cópia de saída centrada em q usando apenas P∪{p}, F e os sucessores de p em U. As imagens dos dois ramos podem depender de q. É a propriedade Can de [Pivot.lean](Pivot.lean). Uma cópia inteiramente em U basta, pois podemos trocar apenas o centro e tomar para F as imagens fora das duas raízes e do centro. Veja fixed em [Bridge.lean](Bridge.lean).

## 2. Aproveitar as posições antigas

Na árvore de saída T formada por o, B e C, retire sucessivamente fontes diferentes de o, interrompendo ao atingir uma retirada para s≤11 ou duas para s≥12. Denote o conjunto retirado por E. As duas raízes ficam, pois recebem de o. Nenhum arco vem da parte restante para E.

Se atingimos a meta, T sem E é uma floresta de ordem 2s+1−|E|. A indução aplicada à floresta induzida cabe exatamente em m pontos. Quando a meta não é atingida, a parte restante é uma arborescência dirigida para fora de o. De fato, cada componente da floresta orientada tem uma fonte, e seguir predecessores a partir de qualquer ponto leva à única fonte o. A seção 3 mostra que essa arborescência também cabe em U.

Fixe uma cópia da parte restante e chame de p a imagem de o. Para cada q em P∪{p}, use q como centro. Coloque E em P sem q. Há pelo menos dois pontos disponíveis e uma floresta orientada de até dois vértices sempre cabe neles, inclusive se houver um arco entre os retirados. Todo ponto antigo vence todo U, logo os arcos de E para a parte restante são respeitados. A troca de centro preserva suas duas saídas. Tome F igual às imagens fixas em U dos dois ramos, excetuadas as raízes e as posições retiradas. Assim Can vale mesmo que a recolocação dependa de q. [Lift.lean](Lift.lean) verifica a troca, a injetividade e os arcos. Pivot.deleted em Result.lean conclui Embeds D G quando a meta de retirada é atingida.

## 3. Quando só o é fonte

Sejam r=2s+1−|E| e b o número de vértices que têm filhos na arborescência restante. Cada um dos dois ramos ainda tem ao menos dois vértices. Portanto b≥3.

### Percurso em ordem mediana

Toda arborescência de saída de ordem r com b pais cabe num torneio de ordem N se 2r≤N+b+1. Eis a demonstração para o uso aqui. Escolha uma ordem de 0 a N−1 maximizando o número de arcos para a direita. Em cada intervalo (l,i] pelo menos metade dos pontos perdem para l, pois mover l para depois de i não aumenta esse número. Ponha a raiz na posição zero. Visite os pontos da esquerda para a direita. Entre os pais já colocados que ainda têm filhos por colocar **e vencem a posição atual**, dê a vez ao de menor índice. Se não houver nenhum, deixe a posição vazia.

Suponha que o percurso falhou. Escreva H para as posições ocupadas e J para as posições de pais colocados, mesmo os já atendidos. Todo vazio i tem um pai anterior ainda pendente naquele instante. Caso contrário a árvore já estaria completa. Escolha o último desses pais l. Em (l,i], as posições vencidas por l foram todas ocupadas. Cada pai colocado nesse intervalo terminou antes de i, pela escolha de l. A posição de seu último filho está no intervalo e não é vencida por l, pela prioridade do pai anterior ainda pendente. Essas posições de últimos filhos são distintas. Portanto o intervalo contém pelo menos metade de seu tamanho em ocupados, mais um ocupado adicional por pai no intervalo. Segue que os vazios são no máximo os ocupados que não são pais. Indução no comprimento do prefixo prova a mesma desigualdade no total, usando o prefixo até l se o último ponto do prefixo é vazio. Como falta um vértice, falta também alguma folha. Logo N≤|H|+|H sem J|≤(r−1)+(r−b−1), contradição.

Esse é o caso de raiz única de [R24298](../R24298). O lema Pivot.median aplica Windows.pass_complete às três contas seguintes com N=m. As hipóteses de Trace correspondem a registrar o pai de cada filho e a última posição de atendimento de cada pai, ou N se inacabado. O percurso garante essas hipóteses pelo argumento acima.

* Para s≤11 e E vazio, bastam três pais.
* Para s≥12 e uma retirada, bastam três pais.
* Para s≥12 e E vazio, bastam cinco pais.

### Se há no máximo quatro pais no último caso

Um dos dois ramos tem um único pai, logo é uma estrela dirigida para fora. Chame esse ramo de B. Mostramos até que C pode ter orientação arbitrária. Em U, de tamanho 4s−4, escolha quatro candidatos K com ao menos s−1 sucessores cada. Há no máximo 2s−3 vértices com no máximo s−2 sucessores, pela média no subtorneio que eles induzem.

Para x em K, marque cada sucessor y em U para o qual nenhum ponto de K vence x e y. Cada y é marcado no máximo uma vez, pois entre os pontos de K que vencem y somente uma fonte pode marcar. Há x com até s−1 marcas. Faça de x a raiz da estrela e use todas as marcas entre suas s−1 folhas, completando com outros sucessores.

Reserve os predecessores de x em K e um conjunto de no máximo seis predecessores de x que vençam coletivamente os demais predecessores. De fato, há no máximo 3s−4≤110 predecessores. Retire a cada passo um vértice de grau de saída máximo no resíduo e seus sucessores. Após seis passos, se ainda restassem pontos, sua quantidade mais um seria no máximo 111/64, impossível. A reserva custa no máximo dez posições, todas fora da estrela. Sobram pelo menos 4s−4−s−10≥2s−2 para C. Se a raiz de C vence x, um ponto da segunda reserva vence ambos. Se perde para x, não foi marcada, logo um ponto da primeira reserva vence ambos. Veja [Star.lean](Star.lean), que pressupõe a disponibilidade da estrela em quaisquer s−1 sucessores e a indução para C. Isso completa a prova local.

## 4. Da propriedade local à árvore inteira

A seguir estão as contas de [Finish.lean](Finish.lean) e [Pivot.lean](Pivot.lean). Reutilizamos [R24313](../R24313) para as três primeiras escolhas, com m₀=4s. Cada subconjunto de L de tamanho m₀ contém a cópia de saída inteira por indução. Nas escolhas seguintes usamos Can com o novo m da seção 1. Em ambas as situações, com custo atual u, menos de u pontos de L não são centros possíveis em L. Caso contrário, aplique a propriedade a u desses pontos. Entre os centros possíveis tome p com grau de saída interno mínimo no conjunto desses centros. Pela média, com H=L∩N⁺(p), h=|H|,

    2h+2 ≤ |L|+u.

Seja i=|P| e Q=P∪{p}. Se h+|Q|≤2d+2, podemos concluir como segue.

1. Se h+|Q|≤d+4, reserve Q, H e F. Isso ocupa até 2d+2 posições. Sobram 2a−2 para A. A imagem da raiz de A vence algum q em Q, pois está fora de Q e de seus sucessores comuns H. Use a cópia garantida para esse q. É aqui que o conjunto F precisa ser fixo.
2. Se p tiver menos de t sucessores globais, o reparo da R24312 conclui. Use a cópia de saída com centro p. Mantendo B, sobram ao menos M−t−s+1 predecessores de p, pois a raiz de B é sucessora. Refaça C nos sucessores livres se houver 2s−2. Se houver menos, depois de B sobram pelo menos M−1−s−(2s−3) predecessores e manter também C custa no máximo s deles. Em ambos os casos há 2a−2 predecessores livres para A.
3. Caso contrário reserve t pontos em L sem p e t sucessores globais de p. Inclua todo H, compartilhando o máximo possível. A união custa no máximo max(h,2t−h). Junto com Q cabe em 2d+2 desde que d+i≤h+5. Imirja A fora dessa reserva e de Q. Se sua raiz vencer p, use os sucessores de p. Se vencer um centro antigo use as posições de L. Basta preencher primeiro B em t posições e depois C nas 2s−2 ainda livres.
4. Para i≤4 o primeiro e o terceiro testes cobrem tudo. Para i=5, a única lacuna é h=d−1. Se remover qualquer centro antigo deixasse mais de 2d−3 sucessores comuns, cada remoção acrescentaria ao menos d−1 pontos. Os acréscimos são disjuntos porque cada ponto novo falha em exatamente um centro. H e os cinco acréscimos teriam pelo menos 6(d−1)>4d≥M pontos. Portanto podemos remover um centro, ficar com i=4 e aplicar o terceiro teste. Nesta etapa o reparo de grau baixo já foi tratado. A prova formal usa prune da R24313.

Assim, sob falha, acrescentar p força |L novo|+|Q|>4s+2. Os três primeiros passos são possíveis. Depois o limite inferior para L com três, quatro e cinco centros é 4s, 4s−1 e 4s−2, respectivamente. Começando com |L|≤8s e aplicando o piso da recorrência, chega-se à contradição em até cinco passos para 6≤s≤23 e em até seis para 24≤s≤38. Em particular i=5 só é necessário quando d≥32, como exige prune. Pivot.finish verifica a cadeia em Lean. Isto encerra a faixa na demonstração escrita.

## 5. Prova Lean independente a partir de 35

[Return.lean](Return.lean), [Price.lean](Price.lean), [Reclaim.lean](Reclaim.lean) e [Extend.lean](Extend.lean) recuperam posições da reserva de R24314. Para x fora de P, devolva a C cada y de P que perde para x e tem predecessor comum com x em P. Nenhum desses y pode ser tal predecessor, pois perde para x. Ao agrupar (P,x) por Q=P∪{x}, se D é o conjunto das escolhas caras de x em Q, há pelo menos |D|(|D|−1)/2−|D| devoluções somadas. De fato cada arco interno de D gera uma devolução, exceto no máximo uma falha por destino, pela unicidade de uma fonte. Use a tangente inteira com parâmetro l para limitar a soma. O teste de Price.lean com k=18, l=8 e m=4s−4 passa de 35 a 38. Pivot.from35 e from35Dual combinam esse resultado com R24314. O teste isolado com esses parâmetros falha em 34, com margem −741.

## Auditoria e referências

Compile com Lean 4.33.1, Mathlib v4.33.1, módulos anteriores disponíveis no LEAN_PATH, em especial Flex da R24314 e Trace da R24298 com Windows e Extension. Rode `bash recheck.sh`. [axioms.txt](axioms.txt) contém 19 auditorias, apenas propext, Classical.choice e Quot.sound no conjunto. Nenhum axioma do projeto ou sorryAx. As conclusões Lean usam a partição explícita Mixed.Layout. O alvo geral de Sumner continua aberto nesta abordagem.

`python3 check.py > tests.csv` reproduz 11.670 testes. São 1.419 perfis na recorrência, 10.164 simulações do percurso em ordens com a propriedade de metade, 54 orçamentos de estrela e 33 testes do critério de devolução. Apenas os quatro últimos valores de s passam nesse critério isolado. O argumento uniforme usa as seções 1–4. A regra de prioridade deve considerar o primeiro pai pendente que vence o ponto. Esperar somente pelo primeiro pai na fila falhou no teste s=8, e=0, b=3, semente 3. Esse erro do simulador foi corrigido antes da bateria final.

Consultados a indução oficial R4, R24298, R24309–14, a Mathlib local, os quadros principal, R4.H2 e R4.H2.R2.H2 (30, 30 e 1 notas visíveis) e os resumos públicos sobre a conjectura e [Ai e Lian](https://arxiv.org/abs/2608.11667). A cobertura é parcial. Sem reivindicação de prioridade e sem usar relatos externos como premissas.
