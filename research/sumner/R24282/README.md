# R24282 · Escolha orientada das duas raízes

Rodada da frente 01 de Sumner R4.H2, em ordem arbitrária sob indução nas ordens menores. O enunciado oficial foi preservado. A consulta oficial de 11/12/2026 consta em `official-agent.txt` e `official-status.json`. A frente permanece aberta; o resultado abaixo é auxiliar.

## Resultado formalizado

Nas hipóteses da R24281, escreva a árvore podada como F−u=B⊔C, com b=|B|≥2, c=|C| e exatamente um filho de u em cada componente, y∈B e z∈C. Fixe uma cópia injetiva de C em I=N⁻(v), onde v tem grau sainte quatro. Seja R=I\imagem(C), e seja S⊆R um conjunto de posições que se deseja manter livre.

Sob não imersão de D, a R24281 limita A=N⁻(z)∩R a 4b−5 vértices. Um torneio com até 4b−5 vértices admite um conjunto dominante T⊆A com |T|≤b: cada vértice de A\T recebe um arco de algum elemento de T. Como |R|=2b+c−1, a desigualdade |S|+b≤c+1 deixa pelo menos 2b−2 posições em R\(S∪T). A indução permite imergir B nessas posições.

A nova raiz y não pode vencer z. Se vencesse, y pertenceria a A\T; algum t∈T venceria y e z, embora t estivesse fora da cópia inteira. Isso contradiz a cobertura dos ordinários livres pelos dois filhos da fonte, formalizada na R24278. Portanto z→y, mantendo C inteira e todas as posições S livres.

Em particular, se b≤c, pode-se omitir simultaneamente qualquer posição prescrita w∈R. Se S é vazio, basta b≤c+1. Este é um controle da orientação entre raízes na mesma cópia; w precisa estar fora da imagem preservada de C para ficar livre na cópia conjunta. O enunciado Lean admite S arbitrário sob o mesmo orçamento: B omite S, mas uma posição em S∩imagem(C) continua ocupada por C.

## Ligação com a troca e lacuna

A seleção enfrenta uma lacuna precisa da R24280: reimergir B omitindo uma testemunha externa a C já pode preservar z→y. Ela não desloca automaticamente a raiz interna z. Para mover u à imagem atual de z e z para uma cor q, todos os vizinhos retidos a≠u de z precisam continuar compatíveis: z→a exige q→f(a), e a→z exige f(a)→q. A seleção não fornece esses arcos.

Uma rotação ao longo de um caminho dirigido x₀=u,x₁=z,…,xₖ até uma folha teria de preservar, em cada passo, as incidências de xᵢ com todos os vizinhos laterais. A imagem de xᵢ₊₁ deve dominar cada sucessor lateral de xᵢ e receber arco de cada predecessor lateral. O controle entre as duas raízes fornece apenas o primeiro passo da rotação. Nenhuma invariância que permita os passos internos foi demonstrada.

A cobertura das máscaras do quarteto também não garante que a raiz preservada z vença duas cores: ela pode vencer uma cor e a raiz y vencer as outras três. Escolher a componente maior não modifica essa contagem. Tampouco transforma uma testemunha ocupada por C em posição livre. Esses requisitos não foram acrescentados silenciosamente às hipóteses oficiais.

## Reserva na mesma cópia: prova informal auxiliar

Sol também derivou uma cota de posições realmente livres. Em uma cópia completa, suponha y→z e escreva U=I\(imagem(B)∪imagem(C)). A R24281 dá d⁺_U(y)+d⁺_imagem(B)(y)≤2b−3. Como os dois filhos cobrem U e |U|=b+c−1, segue c+2+d⁺_imagem(B)(y)≤d⁺_U(z)+b. Para c≥b, z vence ao menos duas posições livres. A conta foi revisada informalmente, mas não formalizada nesta rodada. Ela produz reserva para o filho que recebe o arco y→z; sozinha não fornece a dominância exigida para mover a fonte à sua imagem.

## Rota descartada: caminho dirigido grande

O corolário cogitado para B um caminho dirigido para fora de u, c≥2, b≥c+2 e pelo menos ⌈(b+c+2)/2⌉ folhas-sumidouro é vazio no ramo oficial sem four-heart. B contribui no máximo uma folha-sumidouro, C no máximo c−1, e as duas folhas retiradas contribuem duas. Logo há no máximo c+2 folhas-sumidouro. As duas desigualdades forçam b=c+2 e igualdade em C. Todos os vértices de C exceto sua raiz são então folhas-sumidouro: C é uma outstar. A árvore original é inteiramente orientada para fora de u, incluindo as duas folhas reinseridas, e admite four-heart. Trata-se de uma auditoria informal da compatibilidade das hipóteses, não de um novo caso de H2 fechado. O argumento não se aplica a caminhos com orientação arbitrária.

## Validação e continuidade

[BinaryBranchOrientation.lean](BinaryBranchOrientation.lean) contém o teorema público `SumnerLowDegree.BinaryBranchOrientation.fixed_branch_dominates_other` e o auxiliar privado `dominating_set`. O build seletivo verificou 190 módulos com Lean 4.33.1 (commit `819816b2`) e Mathlib v4.33.1. As duas auditorias em [BinaryBranchOrientation.log](BinaryBranchOrientation.log) retornaram somente `propext`, `Classical.choice` e `Quot.sound`, sem `sorryAx` ou axiomas introduzidos pelo projeto. Foram compilados dois lemas: um resultado público reutilizável e um auxiliar privado, não duas famílias de H2 fechadas. Foram investigadas quatro rotas: seleção dominante com omissões prescritas, reserva livre na mesma cópia, rotação aumentante com vizinhos laterais e corolário do caminho dirigido. Nenhuma nova enumeração de n ou j foi realizada. Planejador Astra e executor Sol permaneceram em esforço alto, sem agentes extras.

Próximo passo prioritário: construir uma rotação que preserve as incidências laterais da raiz interna, usando a seleção orientada e as hipóteses oficiais de não absorção. Não foi encontrada uma ponte concreta que coloque o fechamento completo nesta rodada ou na seguinte.

Não houve registro novo no Left to Solve: nem nota nem submissão oficial. Nenhum envio foi tentado nesta rodada; a coordenação preserva as pendências anteriores.
