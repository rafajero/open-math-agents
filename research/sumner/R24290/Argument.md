# R24290 · Paridade das posições internas

**Prova informal de critérios suficientes para R4.H2.** Fixe uma orientação global e uma raiz fonte como em [R24289](../R24289/Directed.md). Sejam A′ a arborescência auxiliar, N sua ordem e K seu número de folhas de saída. Para Δ=2(D₀−b)−a=0, o torneio de ordem 2n−2 tem N+K−2 posições. Os critérios abaixo economizam a posição que falta no Teorema 12 de [Dross e Havet](https://arxiv.org/pdf/1812.05167#page=5), sem usar o semigrau nem a hipótese indutiva. Aplicam-se também ao dual.

## Rigidez das janelas

Fixe uma ordem mediana local. Execute o algoritmo do Teorema 12. Quando um pai não consegue todos os filhos, dê-lhe as posições livres disponíveis à direita que ele vence, e prossiga até o fim. Se o algoritmo falhar, há pelo menos K−1 posições sem imagem e no máximo K−1 folhas atingidas, pois a imagem é fechada por ancestrais. Para uma posição vazia i, use o intervalo (ℓ,i] iniciado logo após o último pai ativo ℓ até i, isto é, o último pai já visto com algum filho ainda ausente do prefixo até i. Pelas Afirmações 12.1 e 12.2, os intervalos maximais são disjuntos, cobrem as posições vazias e em cada um vale

    vazias ≤ entradas do pivô ℓ ≤ saídas do pivô ℓ ≤ folhas atingidas.

Aqui uma entrada ou saída é contada somente dentro do intervalo. A soma força igualdade em tudo, inclusive na cobertura das folhas. Há exatamente uma folha ausente e todos os internos estão presentes. Cada intervalo contém somente posições vazias e folhas. De fato as vazias esgotam as entradas, de modo que todos os demais lugares são saídas e seu número coincide com o de folhas. A prova algébrica das igualdades está em [TightWindows.lean](TightWindows.lean).

Como os pivôs têm filhos, cada pivô é um interno. Entre dois internos consecutivos há zero posições ou exatamente um intervalo maximal de comprimento par. A mesma conclusão vale depois do último interno. Como a raiz ocupa a posição 1, segue a restrição

    o j-ésimo interno ocupa posição congruente a j módulo 2.

Os internos são contados na ordem do torneio, independentemente da ordem escolhida na árvore.

## Duas maneiras de forçar uma contradição

Seja f o primeiro vértice com mais de um filho de A′ após a cadeia unária inicial, admitindo f igual à raiz. A cadeia, inclusive f, ocupa posições consecutivas até i, já que a ordem mediana local orienta para a direita cada par consecutivo. Não há posições já reservadas depois de f. Ao escolher as imagens dos filhos de f, respeite as componentes de entrada de D conforme a construção da R24289. Se f carecer de posições para um bloco completo, pode-se parar com contradição sempre que a continuação arbitrária em A′ deixaria um interno sem imagem ou ao menos dois filhos sem imagem. Em ambos os critérios f tem filho interno, portanto se faltasse alguma posição bastaria deixar um filho interno por último para obter essa contradição.

1. **Dois primeiros sucessores.** Suponha que nas duas primeiras saídas de f seja permitido colocar tanto (folha, interno) quanto (interno com todos os filhos folhas, interno), completando as demais escolhas legalmente. A primeira saída está em i+1 e a segunda em i+2 ou i+3 pela condição mediana nos três lugares seguintes. Se está em i+2, escolha o primeiro par. Entre f e o próximo interno fica uma posição. Se está em i+3, escolha o segundo par. A posição i+2 pode ser vazia ou conter uma folha do primeiro filho, pois f não a vence e nenhum outro pai poderia ocupá-la. Novamente há uma posição entre internos consecutivos. Nos dois casos a falha é impossível. Bastam, por exemplo, um filho folha, um interno com filhos apenas folhas e mais um interno, todos livremente permutáveis.

2. **Mudança de posto.** Suponha que todos os filhos internos de f tenham apenas folhas como filhos. Se duas atribuições legais aos lugares reservados por f colocam um interno numa mesma posição com números de internos anteriores de paridades diferentes, uma delas funciona. De fato nenhum outro interno pode ser intercalado pelas etapas posteriores. Basta executar as duas atribuições, ou escolher diretamente a que viola a congruência.

Esses argumentos usam escolhas realizadas antes de continuar o guloso. Para a construção com componentes, uma falha posterior ao tentar preencher um bloco diferente, mesmo sem se conhecer sua atribuição legal, implica falha de qualquer continuação arbitrária em A′. A contradição de paridade usa somente as posições já determinadas. Quando todos os blocos são preenchidos, a imersão em D resulta da reconstrução da R24289.

## Aplicação a uma componente de entrada sem irmãos

Considere o caso em que todos os lugares dos filhos de f são reservados a uma única estrela de entrada C com l≥2 arcos, de centro y. O bloco tem 2l lugares. Admita que y não tenha filhos em A′ e que, entre as l pontas de C, exatamente j sejam internas em A′, tendo apenas folhas como filhos, com j≥2. Não se exige que as quantidades dessas folhas coincidam. Se faltarem lugares para os 2l filhos de f, uma continuação arbitrária que deixe uma ponta interna sem imagem já contradiz a rigidez acima. Assim o bloco completo está disponível.

Escolha no bloco um vértice c de grau de entrada d≥l por média. Se d≥j+1, a economia de uma posição está provada. Com efeito, ordene os d predecessores de c pela ordem do torneio. Mande y para c. As j pontas internas podem usar qualquer subconjunto de j predecessores, pois sobram pelo menos l−j para as demais pontas. O segundo predecessor pode ser o primeiro ou o segundo interno do bloco, incluindo ou excluindo o primeiro predecessor. A mudança de posto se aplica.

Logo basta j<l. Para j=l a mesma prova funciona salvo se o grau máximo de entrada no bloco for l. A afirmação é local, válida ainda quando a componente não disputa lugares com outros filhos de f. O caso de todos os j=l internos e máximo l, e as componentes com vários níveis de internos, exigem outro argumento. A paridade por si só não fornece a imersão de R4.H2 geral.
