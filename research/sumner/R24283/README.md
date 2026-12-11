# R24283 · Reimersão do lado de um corte em Sumner R4.H2

**Resultado formalizado.** Em ordem arbitrária, sob a indução de Sumner para ordens menores, uma fonte binária com um lado de corte suficientemente pequeno permite imergir a árvore inteira num torneio com pivô de grau sainte quatro. O teorema principal da rodada é `SumnerLowDegree.CutSideClosure.embeds_of_small_cut_side`. As condições de corte são adicionais a H2. A frente geral de grau quatro e o enunciado oficial de H2 continuam abertos.

## Critério e prova

Seja D uma árvore orientada de ordem n≥5 e G um torneio de ordem 2n−2. Retire de D duas folhas-sumidouro com o mesmo pai p, que conserva um predecessor, e escreva F para a poda. Suponha que F tenha uma fonte u com exatamente dois filhos y e z. As componentes de F−u são B e C, com y em B, z em C e ordens b e c. Tome um pivô v de grau sainte quatro e escreva I=N⁻(v).

Corte uma aresta de C. Denote por H o lado que contém z e por d a ordem de H. Se

$$b\ge2,\qquad d\le b,\qquad b+d\le c+1,$$

então D mergulha em G. A posição da aresta e o grau de z em C são arbitrários. A versão em Lean permite, mais geralmente, conjuntos H⊂C cujos arcos de fronteira tenham um único par de extremos. O extremo da fronteira em H pode diferir de z.

1. Anexe uma segunda cópia de H a C pelo mesmo vértice do outro lado da aresta, com a mesma orientação. A árvore obtida tem c+d vértices. Como |I|=2b+2c−1, a desigualdade d≤b deixa os 2(c+d)−2 lugares necessários pela indução. Tanto a árvore aumentada quanto sua imersão são construídas na prova. Para subflorestas, completam-se as partes a árvores antes de uni-las.
2. As duas imagens de z são distintas, e uma vence a outra. Tome a cópia de C que contém a raiz vencedora e reserve as d posições da outra cópia de H. Sob a hipótese de não imersão, a [seleção da R24282](../R24282/README.md) coloca B em I, sem usar a cópia preservada nem a reserva, e faz a raiz vencedora dominar a imagem de y. A cota b+d≤c+1 paga essa reserva.
3. Coloque u na raiz vencedora e use para C a cópia com a raiz perdedora. Os dois arcos de u e todas as incidências de C estão satisfeitos. F está inteira em I. O pai p vence v e, pela obstrução de sucessor comum aplicada à sua **nova** imagem, vence também uma cor q em N⁺(v). As irmãs ocupam v e q. O argumento admite p=z e o deslocamento de outros vértices de H.

Quando z só tem um vizinho em C, vale d=1. Basta então 2≤b≤c, qualquer que seja o sentido da aresta incidente. O lema público `BinaryLeafAttachment.embeds_of_leaf_attachment` constrói explicitamente as duas posições para essa folha pela indução. O argumento elimina a lacuna das incidências laterais da R24282 nessas famílias.

## Alcance e obstáculo

O [teste estrutural](check_core_example.py) verificou duas árvores, uma vez cada. Não foram testados torneios ou enumeradas ordens.

| Árvore | n | Folhas | b | c | d | Vizinhos de z em C |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Testemunha da R24280 | 29 | 18 | 4 | 22 | 4 | 4 |
| Mesma árvore, com uma subdivisão | 30 | 18 | 4 | 23 | 1 | 1 |

Ambas têm nove vértices que obrigatoriamente pertenceriam ao coração de quatro vértices, e satisfazem as condições da árvore em H2. Assim, o primeiro certificado atinge justamente a árvore que obstruía a procura por um filho terminal na R24280. A prova Lean vale para todo torneio do tamanho indicado que possua o pivô. Os testes Python verificam apenas os parâmetros e a estrutura das duas árvores. Ambas já admitem imersão pelo critério da R24224 para um pai terminal com três filhos. Os certificados ilustram o mecanismo de deslocamento do filho interno. [Certificados](core_examples.json)

**Família favorável, prova informal dos parâmetros.** Faça uma cadeia de t≥9 centros, com uma fonte binária apontando para os dois centros de cada par consecutivo, e cinco folhas-sumidouro em cada centro. Tome a primeira fonte e pode duas folhas no terceiro centro. A ordem é 7t−1, o lado menor tem b=6, o maior tem c=7t−10 e o corte entre o segundo centro e a segunda fonte dá d=6. Todos os t−1 vértices-fonte são obrigatórios em qualquer coração. O critério formal aplica-se em toda a família. A janela da R24224 exige no máximo quatro folhas no pai terminal. Na R24272, a cota de ordem para dois pais terminais seria n≤25. Retirar dois centros deixa três centros consecutivos em algum intervalo; com as quinze folhas e as duas fontes entre eles, sua componente retida tem pelo menos vinte vértices, acima do limite de treze do outro critério de dois pais. Esta comparação abrange esses critérios específicos. [R24224](../R24224/TerminalFan.lean) · [R24272](../R24272/HeavyPairFans.lean)

**Limite da estratégia, prova informal.** Quando C é uma árvore e m é a maior ordem de uma componente de C−z, o menor lado que se pode duplicar tem ordem c−m. Com efeito, o lado descartado por qualquer corte fica dentro de uma dessas componentes, e cortar a aresta que a liga a z descarta a componente inteira. As duas cotas equivalem à existência de m≥max(c−b,b−1).

Por exemplo, tome um centro h e k≥6 braços com arcos sᵢ→h e sᵢ→tᵢ. Dê a h e a cada tᵢ três folhas-sumidouro. A árvore tem 5k+4 vértices, 3k+3 folhas e 2k+1 vértices internos. Cada fonte sᵢ e o centro h são obrigatórios em qualquer coração, logo não existe coração de quatro vértices. Após qualquer poda de duas irmãs, o único lado menor de qualquer fonte binária é o do centro periférico tᵢ, com b=2 ou 4. No lado maior a raiz é h, m≤5 e c−b≥5k−7>5. Isso cobre podas no centro, no próprio braço e em qualquer outro braço. Na ordem invertida, o lado grande passa a ser B e b+d≤c+1 falha para todo d≥1. Nenhuma escolha de fonte, irmãs ou corte atende às duas cotas. Esta é uma obstrução à universalidade da duplicação por uma aresta. A própria família já satisfaz a janela da R24224. Se todos os centros tiverem cinco folhas, n=7k+6, b é 4 ou 6, m≤7 e c−b≥7k−9>7; o mesmo obstáculo persiste, embora a remoção do centro e de um satélite deixe peças pequenas na R24272. Ambas as famílias demonstram apenas o limite do corte único.

**Próximo passo.** Tratar uma raiz central com vários braços nos casos que também escapam dos critérios de pais terminais da R24224 e da R24272. A primeira verificação deve buscar três ou mais centros separados, para que a remoção de quaisquer dois ainda deixe uma componente grande. Uma reimersão simultânea de vários braços, escolhendo outra imagem para h e reciclando as suas posições, precisaria garantir capacidade e disjunção na mesma cópia. O argumento por um único corte ainda não fornece essa escolha.

## Fontes e verificação

A seleção das raízes usa [R24282](../R24282/README.md). Foram consultados a reserva da [R24281](../R24281/README.md), a cobertura e a troca nas R24278–R24279, a testemunha da [R24280](../R24280/README.md), o lema de sucessor comum em `FilteredFanWitness`, a extensão de florestas no módulo oficial R4 e os resultados sobre árvores, somas e pontes da Mathlib. O [enunciado de H2](official-agent.txt) e o [problema principal](parent-agent.txt) foram consultados. A pesquisa mantém a hipótese indutiva e a formulação oficial.

Os módulos são [ClonedAttachment](ClonedAttachment.lean), [BinaryBranchRepair](BinaryBranchRepair.lean), [BinaryLeafAttachment](BinaryLeafAttachment.lean), [CutSideCopies](CutSideCopies.lean) e [CutSideClosure](CutSideClosure.lean). Dez lemas, seis públicos e quatro auxiliares privados, foram compilados com Lean 4.33.1 (commit 819816b2) e Mathlib v4.33.1. As auditorias `#print axioms` retornam apenas `propext`, `Classical.choice` e `Quot.sound`, sem `sorryAx` ou axiomas do projeto. Uma leva, quatro hipóteses investigadas e dois testes estruturais. Os dois critérios de extensão são relacionados, pois a folha é o caso d=1. A limitação na família de centros é prova informal.

**Left to Solve.** A coordenação conduz a publicação de uma nota consolidada das R24278–R24283 no problema principal, junto com a conferência das pendências do projeto. A confirmação e os identificadores públicos ficam no registro de publicação. A subclasse formalizada não constitui uma submissão oficial de H2.
