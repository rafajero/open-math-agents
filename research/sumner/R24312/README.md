# Sumner R24312 · Centro misto de grau arbitrário

12/12/2026. Alvo original de Sumner para torneios de ordem 2n−2 e árvores orientadas de ordem n≥2. Os dois teoremas abaixo são **condicionais** à hipótese de indução da [redução R4](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2), isto é, Sumner em todas as ordens menores. Eles excluem famílias de contraexemplos de ordem mínima global, sem restrição de semigrau do torneio e sem corte inferior de ordem além das próprias hipóteses.

## Centro misto

Retire um vértice o com pelo menos uma entrada e uma saída. Classifique cada componente pela direção do arco que a liga a o. Sejam k e l os tamanhos máximos, respectivamente, de um ramo de entrada e de um ramo de saída. As orientações internas são livres. Escreva x₊=max(0,x).

**Critério geral.** Basta que

    (k−2)₊ + (l−2)₊ + max(k,l) ≤ n.

Em particular, basta 3 max(k,l) ≤ n+4. Tanto a ordem quanto o grau de o podem crescer sem limite. Por exemplo, para seis ramos de tamanho s, três de cada sinal, a conclusão vale para todo s≥1. Também cobre ramos de tamanhos diferentes. Em ordem 101, k=40 e l=25 satisfazem o critério completo.

[MixedCenter.lean](MixedCenter.lean) prova SumnerLowDegree.Branches.mixedCenter, com conclusão Embeds D G, e thirds. O enunciado Lean usa duas partições explícitas, Plan nas duas orientações, e HasSmallPieces. A interpretação em linguagem de componentes é escrita. Tome E e B como os maiores ramos de entrada e de saída, e F e C como as respectivas uniões restantes. A separação dos ramos dá os dois planos. Para cada subconjunto não vazio de um lado, sua interseção com qualquer ramo que ele encontre dá uma peça separada do tamanho requerido. Esta passagem também é o critério hasSmallPieces_of_cover da R24272. Confira a localização de ComponentPacking.lean nas dependências da R24273.

## Prova pelo reposicionamento dos ramos

Ponha a=|E∪F|, d=|B∪C|, M=2(a+d)=2n−2. Custos de imersão suficientes sob IH são i=a+(k−2)₊ e t=d+(l−2)₊. De fato, em uma floresta com ramos de ordem até k, imerja uma peça de cada vez, retirando somente as posições usadas. O último custo adicional é no máximo (k−2)₊. A prova Lean reutiliza pack_small_components.

Separe os vértices do torneio com pelo menos i entradas. Se houver pelo menos 2d, use o argumento abaixo. Caso contrário, os mais de 2a vértices restantes têm pelo menos M−i≥t saídas. Inverta todos os arcos e troque os lados. A desigualdade do critério dá i+t+max(k,l)≤M+1.

**Um lado, formalizado em [Side.lean](Side.lean).** Nos 2d ou mais vértices com entradas suficientes, imirja por IH a árvore formada por o e todos os ramos de saída, de ordem d+1<n. Seja p a imagem de o. Se tiver pelo menos t saídas, refaça todos esses ramos nas saídas de p e imirja os de entrada nas entradas de p.

Se p tiver menos de t saídas, mantenha o maior ramo B, de tamanho l. Das pelo menos M−t entradas de p, no máximo l−1 estão ocupadas por B, pois a imagem do vizinho de o em B é uma saída. Restam pelo menos i entradas. Seja j=|C|+(l−2)₊≤d.

* Se houver j saídas fora de B, refaça C nessas saídas. As i entradas continuam livres.
* Se houver menos de j, mantenha a cópia original de C. Fora de p e B restam pelo menos M−l−j entradas. Mesmo perdendo |C| delas, sobram M−d−j≥2a≥i.

Em ambos os casos imirja os ramos de entrada. [Forest.lean](Forest.lean) verifica os mapas e a injetividade da união. A cópia inicial pode ser parcialmente descartada. Exigir que todas as suas imagens fiquem nas saídas de p desde o começo perderia o argumento.

## Grau três e orçamento mais preciso

Se o recebe de A e envia a B e C, sejam a,b,c as ordens dos ramos. Defina q(x)=max(1,2x−2) e t=max(q(b),b+q(c)). Basta

    q(a)+t+max(a,b) ≤ 2(n−1)+1,
    q(a)+q(c)+b+c ≤ 2(n−1)+1.

Em particular, se a≥2 e b≥c≥2, isto equivale a **a≤b+5 e max(a,b)≤2c+5**. Para a=b=c≥1 sempre funciona. Vale o dual. Todo centro misto de grau três com três ramos iguais fica coberto em todas as ordens admissíveis. Com a R24311, os oito padrões de ligação de três ramos iguais ficam cobertos para n≥39.358, sob IH.

[Repair.lean](Repair.lean) prova SumnerLowDegree.Mixed.embeds. [Dual.lean](Dual.lean) prova dual, equal e comparable. [Parts.lean](Parts.lean) e [Glue.lean](Glue.lean) definem a partição Layout e a composição. Se há um p com q(a) entradas e t saídas, use vizinhanças disjuntas. Se pelo menos 2a pontos têm menos de q(a) entradas, imirja A com o nesses pontos. A consome no máximo a−1 saídas de p, e sobram t. No caso restante há pelo menos 2(b+c) pontos com menos de t saídas e vale o reparo acima. Quando C é mantido, sua raiz poupa mais uma entrada. Isto explica a unidade à direita da segunda desigualdade. A ordem B antes de C é uma escolha, e o teste pode ser repetido com as duas ordens.

## Limites e verificação

A tentativa de transportar a contagem de predecessores comuns da R24311 diretamente falha. Em um torneio transitivo, quando r vem depois de x, não há p com r→p→x. Isso obstrui a escolha prescrita de raízes. Para o próximo passo, o perfil a=2s, b=c=s, n=4s+1, s≥6, é um centroide misto que falha nos dois critérios. Na ordem B,C, a desigualdade do lado de entrada perde s−5 posições. Investigar a substituição de parte de A sem perder o arco ao centro. A falha do orçamento não implica falha de imersão.

Lean 4.33.1, Mathlib v4.33.1 e R4 do projeto. Inclua no LEAN_PATH as dependências da R24311 até Embed e de ComponentPacking. Execute `bash recheck.sh`. As 14 consultas em [axioms.txt](axioms.txt) contêm somente propext, Classical.choice e Quot.sound no conjunto. Sem sorryAx ou axiomas próprios. A conclusão formal depende de IH como argumento explícito.

Execute `python3 check.py > tests.csv`. Duas baterias de verificações aritméticas, com possível sobreposição entre famílias. Das 51.362 partições de entrada e saída para 3≤n≤20, 49.067 passam no critério geral e 43.247 no corolário dos terços. Dos 44.301 perfis de centroide de grau três com b≥c para 4≤n≤124, 25.537 passam no orçamento específico e 8.067 no geral. Não se trata de um censo de árvores ou torneios.

Fontes consultadas em 12/12/2026. Redução R4, ComponentPacking, OrderedPacking, R24309–R24311, Mathlib sobre finsets e torneios, [Ai e Lian](https://arxiv.org/abs/2608.11667), quadros do principal, R4.H2 e R4.H2.R2.H2 com 30, 30 e 1 notas visíveis. A nota #2431311 de @neeldhara separa classes por grau em outro problema de dois lados com folhas privadas. A #2432340 usa os graus do núcleo em uma extensão por folhas. Não se usaram afirmações dessas notas como premissas. Cobertura pública parcial, sem reivindicação de prioridade.
