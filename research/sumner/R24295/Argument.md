# R24295 · Predecessor comum de três posições

## Alcance

Prova informal de uma condição necessária de não imersão em R4.H2. Aplique também com todas as setas invertidas. Usamos a indução em ordens menores, n ≥ 10, um vértice v de saída quatro e a exclusão de absorção de uma folha-sumidouro. A árvore T deve ter uma fonte p de grau dois com arcos p → ℓ e p → y, onde ℓ é folha-sumidouro. Exigimos outras duas folhas-sumidouro ℓ₁, ℓ₂, com pais a, b diferentes de p. Admitimos a = b e y igual a um ou ambos os pais. As demais ramificações são arbitrárias.

Escreva Q = N⁺(v) e I = N⁻(v). Para x em I ponha M(x) = N⁺(x) ∩ Q. Todo x de I vence uma cor de Q e toda cor vence outra. Com efeito, a não absorção para o par {v,x} dá uma posição externa vencida por ambos, seja x ordinário ou cor.

Retire p, ℓ, ℓ₁, ℓ₂, obtendo uma árvore S com n−4 vértices. Seja d o grau de saída de y em S. Defina

Y = {x ∈ I ∣ |M(x)| ≥ 2 e d⁺(x) ≥ n+d}.

**Proposição.** Se T não se imerge, cada subconjunto de Y de tamanho até três tem um predecessor comum em Y. Em particular |Y| ≥ 19. Se y ∈ {a,b}, a conclusão vale com largura quatro e grau ≥ n+2+d, e quaisquer três ordinários admitem predecessor nessa classe reforçada.

## Prova

Escolha até três ordinários O a omitir. Há 2n−7 ordinários e a indução para S pede 2n−10. Tome uma cópia qualquer de S em I fora de O, identificando doravante seus vértices com as imagens. Sobram n−3 ordinários livres F, incluindo O. Escreva U = M(a) ∪ M(b), não vazio. Sempre que v e uma cor de U estiverem disponíveis para ℓ₁, ℓ₂, podemos recolocá-las, usando a cor no pai que a vence e v no outro.

1. Se w ∈ F vence y, não pode vencer outro elemento de F. Caso contrário, esses dois elementos receberiam p e ℓ e sobrariam v e uma cor de U. Além disso M(w) e U são o mesmo conjunto unitário. De fato, havendo representantes distintos, colocaríamos p em w, ℓ numa cor de M(w) e as duas outras folhas em v e na cor escolhida de U. Logo no máximo um ordinário livre vence y, e nenhum deles de largura ≥ 2.
2. Se x ∈ Q vence y, então x não vence ninguém em F, pelo mesmo uso de p, ℓ. Para cada arco x → t dentro de Q, temos U ⊆ {x,t}, pois p em x e ℓ em t deixariam v e qualquer cor de U diferente dos dois disponíveis.
3. No máximo dois elementos de Q ∪ F vencem y. Se existe w como em 1, cada cor que vence y perde para w por 2 e há no máximo uma. Se nenhum w vence y e três cores vencessem y, por 2 o conjunto U estaria contido em cada um dos três pares dessas cores. A interseção dos três pares é vazia.
4. Portanto y vence ao menos duas cores e, entre as n+1 posições de Q ∪ F, vence pelo menos n−1. Somando v e os d sucessores da cópia, temos y ∈ Y. Se O ⊆ Y, a etapa 1 obriga y a vencer todo O.
5. Se y ∈ {a,b}, então M(y) ⊆ U e |M(y)| ≥ 2. Isso exclui w na etapa 1. Se x ∈ Q vencesse y, tome um sucessor t de x em Q. A etapa 2 daria M(y) ⊆ {x,t}, impossível pois x ∉ M(y). Logo y vence F, Q e v, dando o reforço e a liberdade de escolher O em I inteiro.

A contagem usa o fato geral de que um torneio no qual todo conjunto de tamanho até k tem predecessor comum tem pelo menos 2^(k+1)−1 vértices. Para k = 0 o conjunto vazio exige um vértice. Para k positivo escolha um vértice de grau de entrada no máximo a média. A vizinhança de entrada tem a propriedade para k−1, acrescentando o vértice escolhido a cada conjunto consultado. A indução dá a cota. Para k = 3 obtemos inicialmente 15. Ver também HighSet.lean, common_predecessor_size, para a contagem.

## Relação com o mapa

R24277, PrescribedCut e HighTriangle, usam a omissão de um ordinário e forçam um triângulo de largura ≥ 3. Aqui a terceira folha permite omitir três posições. A conclusão geral de largura ≥ 2 é complementar. A conclusão reforçada exige y pai de uma das folhas. R24226 garante a existência de um pai terminal com ao menos cinco folhas no residual de saída quatro. Assim, dada a fonte p com filho folha, há folhas externas suficientes nesse residual, pois o outro filho de p não pode ser folha se p tem entrada zero e n ≥ 10.

A presença de 19 candidatos não dá uma imersão nem contradiz sozinha as condições de R4.H2. Para omitir cinco posições, retirar mais uma folha exigiria restituir três folhas fora do par p, ℓ. Se os três pais só vencem a mesma cor, v mais essa cor não bastam. Reabrir essa ampliação quando houver controle simultâneo das máscaras ou um sucessor livre adicional.

## Refinamento para 19

O torneio em Y tem a propriedade de Schütte S₃, equivalente à inexistência de um conjunto dominante de até três vértices. A cota 19 é clássica. Veja K. B. Reid, A. A. McRae, S. M. Hedetniemi e S. T. Hedetniemi, [Domination and irredundance in tournaments](https://citeseerx.ist.psu.edu/document?doi=f1c40a0a2b18028dc1ff9914021a77b06c03e4f4&repid=rep1&type=pdf#page=9), Australasian Journal of Combinatorics 29 (2004), 157–172, Teorema 5. Eis uma dedução direta.

Fixe A ⊆ Y com |A| ≤ 2 e seja P o conjunto dos predecessores comuns de A em Y. Se |P| ≤ 3, existe w em Y vencendo todo P, e existe z em Y vencendo A ∪ {w}. Mas z pertence a P, o que dá simultaneamente w → z e z → w. Portanto |P| ≥ 4.

Em particular, para cada x de Y, o torneio nos seus predecessores dentro de Y tem grau de entrada mínimo pelo menos quatro, aplicando o resultado a A = {x,u} para cada predecessor u. Esse torneio é não vazio e tem pelo menos nove vértices pela média. O grau de entrada mínimo em Y é, portanto, pelo menos nove, donde |Y| ≥ 19.

Na variante y ∈ {a,b}, o mesmo argumento dá pelo menos quatro predecessores na classe reforçada para quaisquer dois ordinários, mesmo externos a ela. Para cada ordinário há pelo menos nove predecessores nessa classe.

## Consequência para o semigrau oposto

Na etapa 1, se w ∈ F vence y, os n−4 demais ordinários livres e três cores vencem w. Logo d⁻(w) ≥ n−1. Defina

B = {w ∈ I ∣ |M(w)| ≥ 2 ou d⁻(w) < n−1}.

Mesmo na versão geral, cada trio de B admite predecessor em Y ⊆ B. Para A ⊆ B com |A| ≤ 2, o argumento com P, w e z continua válido, pois A ∪ {w} ⊆ B. Logo A admite pelo menos quatro predecessores em Y. Para cada x ∈ B, os predecessores de x em Y formam um torneio não vazio de entrada mínima quatro. Assim x recebe ao menos nove arcos de Y.

Como n ≥ 10, todos os ordinários têm entrada pelo menos nove, inclusive aqueles fora de B. O pivô tem entrada 2n−7. Como 2n−7 ≥ |Y| ≥ 19, temos n ≥ 13. Cada cor de entrada inferior a nove perde para toda imagem possível de y, pois pela etapa 2 uma cor que vence y perde para os n−3 ordinários livres. O conjunto das imagens possíveis de y nas cópias de S em I está contido em Y e tem a mesma propriedade dos trios, portanto também tem ao menos 19 vértices. Isso exclui tal cor. A cota mais forte de entrada pelo menos n nas cores segue ainda da R24271 sob as hipóteses residuais de R4.H2. Segue que a entrada mínima do torneio inteiro é pelo menos nove. Em particular um pivô de saída quatro e qualquer vértice de entrada até oito garantem a imersão nesta família. Vale o dual por reversão simultânea.
