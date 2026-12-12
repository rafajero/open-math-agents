# Sumner R24289 · Mudança de raiz

A frente 1 de R4.H2 (grau quatro) permanece aberta. [Prova escrita](Directed.md) de uma família incondicional em torneios de ordem 2n−2. Tome uma árvore com H≥2 centros, subdivida cada aresta com nove vértices internos e acrescente a cada centro cinco folhas que recebem arcos dele. Qualquer orientação das ligações é permitida. Também vale o dual. A prova supera a restrição de orientação de R24288 nessa família e dispensa a hipótese indutiva.

A prova usa o Teorema 12 e o Lema 15 de [Dross e Havet](https://arxiv.org/pdf/1812.05167). A mudança de raiz fornece a condição suficiente 3k≤n+d+1 para k folhas e um caminho dirigido de d arestas. A contagem direta das folhas da arborescência auxiliar permite usar qualquer raiz nas duas orientações, bastando Δ=2(D₀−b)−a<0 em uma delas. As definições e a construção estão em Directed.md.

**Extensão com comprimentos desiguais.** Para H≥3, escolha como raiz um centro não terminal do esqueleto e suponha que cada centro tenha pelo menos uma folha-sumidouro própria. Sejam T o número de pontas do esqueleto e L o número de ligações com s≥1 internos tais que 3k≤n+s+1. Basta 2T≤H+L+1. De fato, o excesso D₀−b é no máximo a soma dos excessos dos números de filhos no esqueleto, igual a T−1. Cada uma das L ligações dá um caminho dirigido de comprimento pelo menos s ou um interno que aponta para seu filho. Na ausência do primeiro caso temos a≥H+L≥2(T−1)+1.

## Lema local usado na alternativa sob indução

Em S de tamanho pelo menos 15g+18+h tome z de grau de saída máximo. Reserve até h predecessores locais. Sejam O as saídas de z e P as entradas não reservadas. Cabem g braços disjuntos, cada qual com um caminho dirigido de dez vértices iniciado em O e cinco folhas de saída no final, além de cinco folhas próprias de z.

Para y em T⊆P, pelo menos 1+d⁺_T(y) elementos de O vencem y, comparando as vitórias de y em T, em O e sobre z com o grau de z. Aplique mixed_batch para construir m≤g braços usando X⊆O e Y⊆P, com |X|+|Y|=15m e |X|≤m+5. Ao terminar, m=g ou sobram no máximo doze vértices em P. A construção recursiva, enquanto restam pelo menos treze elementos em T e falta algum braço, escolhe ℓ=max(1,19−|T|) e reserva em T uma cauda de 10−ℓ vértices mais cinco folhas. Seu início y vence pelo menos ⌊|T|/2⌋ elementos de T. Após a recursão no restante, escolhe um prefixo de ℓ vértices entre as entradas livres de y em O. As cotas de disponibilidade e disjunção estão em Spokes.lean.

Se m<g, restam em O pelo menos 15g+17−15m−12=15(g−m)+5 posições. Cada braço puro exige 19 posições pelo lema da vassoura e usa 15, logo o último dispõe de pelo menos vinte. Se m=g, a cota |O|≥⌊|S|/2⌋ e |X|≤g+5 deixa pelo menos cinco posições para g≥1. Para g=0 não se gastou nenhuma. Escolha por último as cinco folhas de z.

## Escopo da verificação

* BroomPath.lean prova o lema da vassoura e o controle do primeiro vértice. Spokes.lean prova a oferta de entradas e a etapa mista. A conclusão local acima é escrita.
* RootShift.lean verifica contas de mudança de raiz e limites numéricos sob hipóteses explícitas. A correspondência combinatória e o uso de Dross e Havet permanecem em prova escrita. Logs em Lean 4.33.1 junto às fontes.
* Execute python check.py para reproduzir 51.344 verificações estruturais com multiplicidades, incluindo 50.360 vetores de pais e orientações de ordem 3 a 7, 324 perfis da família e 660 perfis de fronteira. Em 1.459 casos a contagem direta funciona mesmo onde o limite por γ otimizado falha. Em 609 ambos falham. Nenhum torneio foi enumerado.
* Na estrela de ligações dirigidas para dentro com nove internos e seis folhas-sumidouro por centro, o mínimo de Δ passa de −1 com 14 centros para 0 com 15. É um limite do teste. Outras reduções ainda podem se aplicar. Próximo passo prioritário é explorar o grau quatro para economizar uma posição quando o melhor déficit é zero e as reduções anteriores não se aplicam.
