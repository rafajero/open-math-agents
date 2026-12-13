# Sumner R24319 · Cortes em um centro misto

12/12/2026. Passo indutivo para [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2). D é uma árvore orientada de ordem n e G é qualquer torneio de ordem 2n−2. A hipótese Induction.SmallerSumner n é Sumner para todas as ordens menores. Os teoremas de imersão excluem configurações de um contraexemplo mínimo. Não foi resolvida a conjectura nem toda a frente de semigrau quatro.

## Um critério para três ramos

Use a partição [Mixed.Layout](../R24312/Parts.lean) com centro o, A de entrada e B,C de saída. As letras minúsculas denotam cardinalidades, a,b≥2 e 1≤c≤b. Um corte de tamanho r em L consiste em um sumidouro s de L distinto de o e em r vértices de L sem o nem s que ficam separados de o e de todo o restante após remover s. Pode-se tomar a união de várias componentes. Veja a definição [Cut](SinkCut.lean).

[tripleCut](TripleCut.lean) conclui Embeds D G se as duas condições abaixo forem satisfeitas.

- b≤2c+8 ou há corte de tamanho r em {o}∪A∪C com b≤2c+8+2r.
- a≤c+6 ou há corte de tamanho s na orientação reversa de {o}∪B∪C com a≤c+8+2s. Na orientação original, o vértice removido é uma fonte.

Este é um critério adicional. [mixed8](../R24318/Mixed8.lean) continua disponível em toda sua faixa sem hipóteses de corte.

**Raiz de C sumidouro.** Se a raiz w de C não envia arcos em C, removê-la separa C sem w. Assim r=c−1 e bastam b≤4c+6 e a≤c+6. [four](RootSink.lean) não impõe outra restrição às orientações internas. Por exemplo, a=10, c=4, b=22 ultrapassa o limite b≤16 de mixed8.

**Sem cota para b/c.** [paired](BalanceCut.lean) exige r≥a−2 e s≥b−2 e permite b≤2a+2c+4 e a≤2b+c+4. Tome a=b=t≥2 e c=1. Um exemplo concreto usa u→o, o→v, o→w, u→x e y→v. Ligue os demais t−2 vértices de A a x apontando para x e os de B a y apontando para fora de y. Os cortes em x e y têm tamanho t−2. A interpretação desse exemplo é escrita. O teorema Lean aceita cortes gerais, independentemente dessa forma de estrela.

**Centroide.** Quando 2a,2b≤n, [balancedCut](BalanceCut.lean) dá outra condição suficiente. Para o primeiro lado basta a≤c+7 ou a≤c+7+2r com corte. Para o segundo basta b≤5 ou b≤7+2s com corte reverso. Segue de b≤a+c+1 e a≤b+c+1.

## Prova e extensão a grau arbitrário

[wide](Wide.lean) usa Branches.Plan com uma ligação única de o para B. Escreva O,I para os sucessores e predecessores de p em G, k=2b−2−|O|. Suponha 1≤k≤3+2r e |O|≥b+c+max(0,c−2). Então |I|=2a+2c+1+k.

Em L={o}∪A∪C remova o sumidouro do corte e adie os r vértices separados. Adicione k folhas artificiais de saída a o. A floresta tem m=a+c−r+k vértices. Pela cota inferior de |O| temos k≤b, logo m<n. A desigualdade 2m−2≤|I| equivale a k≤3+2r. Use a indução em I por meio de Leaves.extra da R24318. Restam pelo menos a+c+1+r pontos de I, suficientes para encaixar os r vértices adiados. Não há arestas entre as partes depois de remover o sumidouro. Restaure-o em p. Todas as suas arestas vêm de I. Esse é [splitSink](SinkCut.lean).

As imagens K das k folhas são sucessores livres da imagem do centro. Encaixe B em O∪K. Se a raiz cair em K, junte as cópias. Se cair em O, use p como centro, refaça A em I sem K e C em O fora da cópia de B. A prova permite C vazio.

[sideCut](SideCut.lean) integra essa construção à escolha do centro. [mixedCut](CenterCut.lean) usa os dois planos e limites HasSmallPieces da R24312. Em cada direção pode-se usar Fits da R24318 ou uma ligação única para B, corte de tamanho r na parte complementar e (k₀−2)₊+b≤a+2c+6+2r, com k₀ limitando o tamanho das componentes de A. Aplicar ao lado oposto com os arcos invertidos. TripleCut constrói os dois planos e as cotas de componentes diretamente a partir do Layout.

## Auditoria e limite

Lean 4.33.1. Incluir no LEAN_PATH as dependências anteriores até R24318, inclusive Center8 e Mixed8, e executar `bash recheck.sh`. [11 consultas em sete módulos](axioms.txt) usam apenas os axiomas padrão. Manter o nome SinkCut para não sombrear Cut da R24314. A recompilação da [R24318](../R24318) também foi confirmada com as 22 auditorias originais.

Executar `python3 check.py > tests.csv`. As 8.292 verificações aritméticas compreendem 4.096 fronteiras b=4c+6, 4.096 pares a=b com c=1 e 100 falhas da estimativa sem corte adicional. Em b=2c+9, k=4 e r=0 falta uma posição na primeira floresta. O cálculo não fornece contraexemplo. Próxima prioridade para retirar uma folha artificial sem perder o quarto sucessor, ou provar uma alternativa estrutural nos casos em que todo sumidouro é folha.

Consultados R4, R24312–18, Mathlib local sobre florestas, quadros principal e subproblemas R4.H2 e R4.H2.R2.H2. Cobertura pública parcial. Nenhum resultado externo novo assumido.
