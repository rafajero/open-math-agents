# R24280 · Limites das rotas para a fonte binária

Diagnóstico da frente 01 de Sumner R4.H2, em ordem arbitrária sob indução nas ordens menores. O alvo não foi alterado. Não houve novo lema Lean nem prova do enunciado completo; a frente permanece aberta.

## Meta e resultado

A R24279 desloca uma fonte binária para a imagem de um filho terminal dominante. Esta rodada tentou remover a hipótese terminal por três rotas: omissões simultâneas e escolha extremal da cópia; flexibilidade da raiz de uma componente e alto escore; escolha de outra fonte na árvore. Nenhuma delas produziu, sob todas as hipóteses do residual, a reserva individual ou a cópia reparável necessária.

Omissões são escolhidas antes da cópia, enquanto os filhos que dominam os vértices omitidos dependem dessa cópia. A cobertura conjunta não escolhe o lado dominante nem preserva suas imagens ao trocar as omissões. Maximizar uma reserva não fornece uma melhoria sem uma troca válida; nenhuma foi encontrada para filho interno arbitrário. Isto é uma lacuna, não uma demonstração de impossibilidade da estratégia.

## Capacidade do empacotamento

Se as duas componentes de F−u têm ordens b≤c, b+c=n−3, os lemas existentes de `OrderedPacking` fornecem informalmente capacidade para omitir qualquer conjunto de até min(2b+1,c+1) posições ordinárias quando b≥2; para b=1, a cota é min(3,c). São as duas desigualdades 2c−2≤2n−7−k e (b+c)+(b−2)≤2n−7−k, com subtração natural. Essa aplicação não foi formalizada e não resolve a escolha individual dos sucessores.

Um reparo por reimersão da componente de ordem b pode usar uma fonte candidata t que vença a raiz preservada e tenha escore global pelo menos n+b−3. A contagem inclui a reciclagem das imagens da componente retirada. A existência desse t e a orientação exigida não foram derivadas; por isso não foi criado mais um lema condicionado a essa existência.

## Escolher outra fonte não basta

[structural_witness.py](structural_witness.py) constrói uma árvore orientada de ordem 29: cinco fontes binárias alternam com seis vértices internos num caminho, e cada vértice interno tem três folhas-sumidouro. Há 18 folhas e 11 vértices internos. Ela satisfaz as desigualdades da árvore em H2 e não possui four-heart: nove vértices têm simultaneamente grau entrante diferente de um e grau sainte diferente de um, portanto teriam de estar nos quatro vértices centrais.

Foram verificadas todas as 18 podas de duas folhas-sumidouro irmãs. Em cada uma, as cinco fontes continuam binárias e todos os seus filhos conservam uma saída. Nenhuma fonte tem filho terminal, independentemente da escolha de imagens num torneio. São 18 casos de poda, com 90 verificações internas de fontes, sobre uma única árvore. O resultado refuta apenas a inferência de que as condições da árvore em H2 garantem acesso ao lema terminal da R24279. Não é contraexemplo a Sumner.

## Balanço e flexibilidade não garantem escore alto

[check_score_bridge.py](check_score_bridge.py) verifica um torneio de ordem 56, correspondente a n=29. Um pivô v vence um quarteto cíclico Q e perde para 51 ordinários, que formam um torneio circular regular. Oito ordinários têm largura um e 43 têm largura três. O torneio satisfaz o balanço, as quatro cotas de coluna e as seis cotas de interseção da R24277, tem semigraus mínimos 4 e 26, e permanece fortemente conexo após qualquer remoção de até um vértice. O quarteto contém também um triângulo com dois vértices de grau sainte interno um.

Nenhum ordinário tem escore acima de 29, enquanto o critério de reimersão para b=5 pede 31. Num teste separado sobre o mesmo torneio, após fixar um caminho de cinco ordinários, todas as 46 posições restantes podem receber a raiz de uma outstar de ordem 21. Portanto muitas opções de raiz também não forçam o escore. Este teste de raiz é auxiliar; não afirma que essa outstar é uma componente da árvore anterior ou que satisfaz as condições de árvore de H2.

O host passa a não absorção para j=1: cada um dos 1.540 pares tem uma testemunha externa que perde para ambos. Mas falha para j=2: Z={v,q2,q3,x3} tem quatro vértices e cada um dos 52 externos vence pelo menos dois membros de Z. O certificado é proibido pela hipótese global de não absorção de sumidouros em H2 quando a árvore tem ao menos duas folhas-sumidouro, como a árvore de ordem 29 acima. Assim o exemplo NÃO satisfaz todas as hipóteses de H2 e NÃO refuta Sumner. Identifica precisamente uma hipótese global que o salto de balanço/flexibilidade para escore omitia.

## Validação e próximo passo

As verificações são finitas e exatas em Python; os scripts e resultados são reproduzíveis. A leva consolidada contém uma árvore e um torneio, com 1.663 registros individuais: 18 podas, 104 verificações do host e das raízes, e 1.541 testes de absorção. As 90 checagens de fontes são internas às 18 podas, sem contagem dupla. Foram investigadas três rotas e demonstrados zero lemas novos. Não houve compilação ou auditoria de axiomas de um teorema novo, pois nenhum arquivo Lean foi criado. Os resultados anteriores não mudaram de status.

Próximo enunciado preciso, no residual com pelo menos duas folhas-sumidouro e n≥4: para Z={v,a,b,x}, com a,b no quarteto e x ordinário, suponha que cada cor fora de {a,b} vença ao menos dois membros de Z. A não absorção para j=2 obriga um ordinário w com a→w, b→w e x→w: todo ordinário já vence v, e uma testemunha externa que vença menos de dois membros de Z deve perder para os outros três. No quarteto do teste, a=q2 e b=q3, basta q0→x. Esse argumento, proposto pela coordenação e revisado por Astra, é uma prova informal curta, não um novo lema Lean. Falta garantir que w esteja fora da imagem da componente preservada e transformar essas testemunhas em uma reserva suficiente, usando a mesma cópia. A simples existência de w não fecha o filho interno. Não foi isolada uma tentativa de fechamento suficientemente concreta para justificar escalada de esforço.

Não houve registro novo no Left to Solve: nem nota nem submissão oficial. Nenhum envio foi tentado nesta rodada. A fila anterior é tratada pela coordenação; o diagnóstico fica registrado para a próxima contribuição consolidada.
